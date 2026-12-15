// Copyright 2025 PRAGMA
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

use std::{
    collections::BTreeMap,
    net::SocketAddr,
    num::NonZeroUsize,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::Duration,
};

use amaru_kernel::{NonEmptyBytes, Peer};
use amaru_observability::{Instrument, debug, debug_span, info};
use amaru_ouroboros::{ConnectionId, ConnectionProvider};
use amaru_pure_stage::BoxFuture;
use bytes::{Buf, BytesMut};
use futures_util::{FutureExt, future::join_all};
use parking_lot::Mutex;
use socket2::{Domain, Socket, Type};
use thiserror::Error;
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{
        TcpListener, TcpStream,
        tcp::{OwnedReadHalf, OwnedWriteHalf},
    },
    sync::{Mutex as AsyncMutex, mpsc, watch},
    task::{JoinError, JoinHandle},
};
use tokio_util::sync::CancellationToken;

/// The write half of a connection.
///
/// Once abort has set `SO_LINGER` 0, dropping this half must not call `shutdown(Write)`.
/// That shutdown queues a FIN and ignores the linger option. `forget` leaves the abort
/// to the last close of the socket, including when the task that meant to do it is cancelled.
struct WriteHalf {
    half: Option<OwnedWriteHalf>,
    aborted: Arc<AtomicBool>,
}

impl Drop for WriteHalf {
    fn drop(&mut self) {
        if self.aborted.load(Ordering::Acquire)
            && let Some(half) = self.half.take()
        {
            half.forget();
        }
    }
}

pub struct Connection {
    peer_addr: SocketAddr,
    /// `getsockname` after the handshake. The IP is concrete. The port is the listen port
    /// when outbound sockets bind to it, and an ephemeral source port otherwise.
    local_addr: SocketAddr,
    reader: Arc<AsyncMutex<(OwnedReadHalf, BytesMut)>>,
    writer: Arc<AsyncMutex<WriteHalf>>,
    /// Cumulative application bytes written via [`ConnectionProvider::send`].
    /// Mutated only while holding the connections map lock.
    bytes_sent: u64,
    /// Cumulative application bytes delivered via [`ConnectionProvider::recv`].
    /// Mutated only while holding the connections map lock.
    bytes_recv: u64,
    /// Duplicate of the TCP socket, used to set `SO_LINGER` 0. The option applies to the
    /// underlying connection, including the split halves. Both close and reset set it so the
    /// last close of the socket aborts instead of sending a FIN.
    linger: Mutex<Option<socket2::Socket>>,
    /// Set once `SO_LINGER` 0 has been applied. A second abort is then a no-op.
    /// Shared with the write half, so a drop of that half after this task is gone still forgets it.
    aborted: Arc<AtomicBool>,
    /// Tripped by close and reset. In-flight send and recv select on it and drop their socket lock.
    cancel: CancellationToken,
}

impl Connection {
    pub fn new(tcp_stream: TcpStream, read_buf_size: usize) -> std::io::Result<Self> {
        tcp_stream.set_nodelay(true)?;
        // Windows loopback accepts many megabytes into the default send buffer, so a peer that
        // stops reading never stalls `write_all`. Tests cap the buffer so that case can be reached.
        #[cfg(test)]
        socket2::SockRef::from(&tcp_stream).set_send_buffer_size(8 * 1024)?;
        let peer_addr = tcp_stream.peer_addr()?;
        let local_addr = tcp_stream.local_addr()?;
        let linger = socket2::SockRef::from(&tcp_stream).try_clone().ok();
        let (reader, writer) = tcp_stream.into_split();
        let aborted = Arc::new(AtomicBool::new(false));
        Ok(Self {
            peer_addr,
            local_addr,
            reader: Arc::new(AsyncMutex::new((reader, BytesMut::with_capacity(read_buf_size)))),
            writer: Arc::new(AsyncMutex::new(WriteHalf { half: Some(writer), aborted: Arc::clone(&aborted) })),
            bytes_sent: 0,
            bytes_recv: 0,
            linger: Mutex::new(linger),
            aborted,
            cancel: CancellationToken::new(),
        })
    }

    /// Discard unsent bytes. The last close of this socket then aborts the connection.
    ///
    /// A second call is success: the option is already set. When the duplicate is missing
    /// or rejects the option, this sets it on the write half if that half is free. When the
    /// half is busy, this fails and the caller keeps the id. `SO_LINGER` is not set, so
    /// dropping the socket then would send a FIN.
    fn abort(&self) -> std::io::Result<()> {
        if self.aborted.load(Ordering::Acquire) {
            return Ok(());
        }
        // The guard must end before the socket is put back. `if let` would keep it
        // for the whole body, and locking `linger` again never returns.
        let duplicate = {
            let mut slot = self.linger.lock();
            slot.take()
        };
        if let Some(sock) = duplicate {
            if sock.set_linger(Some(Duration::ZERO)).is_ok() {
                self.aborted.store(true, Ordering::Release);
                return Ok(());
            }
            // The spare socket rejected linger. The connected socket can still accept it.
            *self.linger.lock() = Some(sock);
        }
        // No usable duplicate. The option can still be set on the write half when this task can take it.
        let Ok(guard) = self.writer.try_lock() else {
            return Err(std::io::Error::other("could not duplicate the socket to abort"));
        };
        let Some(half) = guard.half.as_ref() else {
            self.aborted.store(true, Ordering::Release);
            return Ok(());
        };
        socket2::SockRef::from(half.as_ref()).set_linger(Some(Duration::ZERO))?;
        self.aborted.store(true, Ordering::Release);
        Ok(())
    }

    /// Drop the duplicate this connection would use to set linger. Tests use this to force the
    /// path that has to borrow the write half instead.
    #[cfg(test)]
    fn discard_duplicate(&self) {
        drop(self.linger.lock().take());
    }

    /// Replace the duplicate with an open file that is not a socket. `set_linger` then fails,
    /// which is the path that used to lock `linger` twice.
    #[cfg(all(test, unix))]
    fn install_unusable_duplicate(&self) -> std::io::Result<()> {
        let file = std::fs::File::open("/dev/null")?;
        let fd = std::os::fd::IntoRawFd::into_raw_fd(file);
        // SAFETY: `fd` is open. `Socket` becomes its owner and closes it.
        let sock = unsafe { <socket2::Socket as std::os::fd::FromRawFd>::from_raw_fd(fd) };
        *self.linger.lock() = Some(sock);
        Ok(())
    }

    pub fn peer_addr(&self) -> SocketAddr {
        self.peer_addr
    }

    fn byte_counts(&self) -> (u64, u64) {
        (self.bytes_sent, self.bytes_recv)
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }
}

struct Connections {
    connections: BTreeMap<ConnectionId, Connection>,
    next_id: ConnectionId,
}

impl Connections {
    fn new() -> Self {
        Self { connections: BTreeMap::new(), next_id: ConnectionId::initial() }
    }

    fn add_connection(&mut self, connection: Connection) -> ConnectionId {
        let id = self.next_id.get_and_increment();
        self.insert(id, connection);
        id
    }

    fn insert(&mut self, id: ConnectionId, connection: Connection) {
        self.connections.insert(id, connection);
    }

    fn get(&self, id: &ConnectionId) -> Option<&Connection> {
        self.connections.get(id)
    }

    fn get_mut(&mut self, id: &ConnectionId) -> Option<&mut Connection> {
        self.connections.get_mut(id)
    }

    fn remove(&mut self, id: &ConnectionId) -> Option<Connection> {
        self.connections.remove(id)
    }
}

#[derive(Clone)]
pub struct TokioConnections {
    inner: Arc<Inner>,
}

/// A listener failure reported during shutdown.
#[derive(Debug, Error)]
pub enum ListenerError {
    #[error("listener accept failed: {0}")]
    Io(#[from] std::io::Error),
    #[error("listener task failed: {0}")]
    Join(#[from] JoinError),
}

struct Inner {
    connections: Mutex<Connections>,
    read_buf_size: usize,
    incoming_tx: mpsc::Sender<PendingAccept>,
    incoming_rx: AsyncMutex<mpsc::Receiver<PendingAccept>>,
    shutdown: CancellationToken,
    tasks: AsyncMutex<BTreeMap<SocketAddr, JoinHandle<std::io::Result<()>>>>,
    first_listener: watch::Sender<Option<Result<SocketAddr, Arc<std::io::Error>>>>,
    /// Outbound sockets bind to [`Self::outbound_bind`] when this is set.
    ///
    /// Fixed when the provider is built.
    bind_outbound_to_listen_port: bool,
    /// Local address of the most recent successful listen, including a kernel-assigned port.
    outbound_bind: Mutex<Option<SocketAddr>>,
    /// Test hook. `close` waits after linger is set and before the id is removed.
    #[cfg(test)]
    close_park: Mutex<Option<ClosePark>>,
}

impl Drop for Inner {
    fn drop(&mut self) {
        for task in self.tasks.get_mut().values() {
            task.abort();
        }
        // A shutdown that was cancelled, or a connection accepted after shutdown
        // took its snapshot, still has to abort. The write half sends a FIN when
        // it is dropped without this.
        for connection in self.connections.get_mut().connections.values() {
            connection.cancel.cancel();
            let _ = connection.abort();
        }
    }
}

impl TokioConnections {
    /// Outbound sockets bind to the listen port. [`Self::new`] uses that default.
    pub fn with_bind_outbound_to_listen_port(read_buf_size: usize, bind_outbound_to_listen_port: bool) -> Self {
        let (incoming_tx, incoming_rx) = mpsc::channel(128);
        let inner = Arc::new(Inner {
            connections: Mutex::new(Connections::new()),
            read_buf_size,
            incoming_tx,
            incoming_rx: AsyncMutex::new(incoming_rx),
            shutdown: CancellationToken::new(),
            tasks: AsyncMutex::new(BTreeMap::new()),
            first_listener: watch::channel(None).0,
            bind_outbound_to_listen_port,
            outbound_bind: Mutex::new(None),
            #[cfg(test)]
            close_park: Mutex::new(None),
        });
        Self { inner }
    }

    /// Cumulative TCP application bytes `(sent, received)` for an open connection.
    ///
    /// Counts payload delivered through [`ConnectionProvider::send`] /
    /// [`ConnectionProvider::recv`] (mux SDUs), not pure TCP/IP headers.
    pub fn byte_counts(&self, conn: ConnectionId) -> Option<(u64, u64)> {
        self.inner.connections.lock().get(&conn).map(Connection::byte_counts)
    }

    pub fn new(read_buf_size: usize) -> Self {
        Self::with_bind_outbound_to_listen_port(read_buf_size, true)
    }

    /// Wait for the first listen attempt to finish, retaining its address or original I/O error.
    ///
    /// Later listener restarts do not change this result. If no listen attempt completes,
    /// the caller must cancel this wait when its network manager terminates.
    pub async fn wait_for_listener(&self) -> Result<SocketAddr, Arc<std::io::Error>> {
        let mut receiver = self.inner.first_listener.subscribe();
        loop {
            if let Some(result) = receiver.borrow_and_update().clone() {
                return result;
            }
            receiver.changed().await.map_err(|error| Arc::new(std::io::Error::other(error)))?;
        }
    }

    /// Cancel pending accepts, stop and join all listener tasks, then close every active connection.
    ///
    /// New listeners are rejected once shutdown begins.
    ///
    /// Return every listener I/O and task failure, excluding expected task cancellations.
    pub async fn shutdown(&self) -> Vec<ListenerError> {
        self.inner.shutdown.cancel();
        let tasks = std::mem::take(&mut *self.inner.tasks.lock().await);
        tasks.values().for_each(JoinHandle::abort);
        let failures = join_all(tasks.into_values())
            .await
            .into_iter()
            .filter_map(|result| match result {
                Ok(Err(error)) => Some(ListenerError::Io(error)),
                Err(error) if !error.is_cancelled() => Some(ListenerError::Join(error)),
                Ok(Ok(())) | Err(_) => None,
            })
            .collect();

        // Stay in the map until linger is set. Dropping a connection whose abort failed
        // queues a FIN, and the id is what a later shutdown uses to try again.
        let ids: Vec<ConnectionId> = self.inner.connections.lock().connections.keys().copied().collect();
        for id in ids {
            let writer = {
                let guard = self.inner.connections.lock();
                let Some(connection) = guard.connections.get(&id) else { continue };
                connection.cancel.cancel();
                if connection.abort().is_ok() { None } else { Some(Arc::clone(&connection.writer)) }
            };
            let Some(writer) = writer else {
                drop(self.inner.connections.lock().connections.remove(&id));
                continue;
            };
            let held = writer.lock().await;
            let linger_set = {
                let guard = self.inner.connections.lock();
                let Some(connection) = guard.connections.get(&id) else { continue };
                if connection.aborted.load(Ordering::Acquire) {
                    true
                } else if let Some(half) = held.half.as_ref()
                    && socket2::SockRef::from(half.as_ref()).set_linger(Some(Duration::ZERO)).is_err()
                {
                    false
                } else {
                    connection.aborted.store(true, Ordering::Release);
                    true
                }
            };
            if linger_set {
                drop(held);
                drop(self.inner.connections.lock().connections.remove(&id));
            }
        }
        let mut incoming = self.inner.incoming_rx.lock().await;
        incoming.close();
        while let Some(pending) = incoming.recv().await {
            drop(pending);
        }

        failures
    }
}

async fn connect(peer: Peer, resource: Arc<Inner>, timeout: Duration) -> std::io::Result<ConnectionId> {
    let addr = SocketAddr::from(peer);
    let stream = tokio::time::timeout(timeout, connect_stream(&resource, addr)).await??;
    debug!(network::connection::CONNECTED, peer);
    let mut connections = resource.connections.lock();
    let id = connections.add_connection(Connection::new(stream, resource.read_buf_size)?);
    Ok(id)
}

impl ConnectionProvider for TokioConnections {
    fn listen(&self, address: SocketAddr) -> BoxFuture<'static, std::io::Result<SocketAddr>> {
        let inner = self.inner.clone();
        let first_listener = inner.first_listener.clone();

        Box::pin(
            async move {
                let mut tasks = inner.tasks.lock().await;
                if inner.shutdown.is_cancelled() {
                    return Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "connection listener shut down"));
                }

                // If a listener already exists for this address, abort and join it.
                // This allows supervised restarts to work correctly.
                if let Some(task) = tasks.get_mut(&address) {
                    info!(network::connection::LISTENER_RESTART, address = address.to_string());
                    task.abort();
                    // Wait for the task to complete so the TcpListener is dropped and the port is released.
                    let _ = task.await;
                    tasks.remove(&address);
                }

                if inner.shutdown.is_cancelled() {
                    return Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "connection listener shut down"));
                }

                // Bind the listener with SO_REUSEADDR
                let listener = bind_address(address)?;
                let local = listener.local_addr()?;
                *inner.outbound_bind.lock() = Some(local);
                debug!(network::connection::LISTENING, local = local.to_string());

                // Accept incoming connections and send them into the channel.
                let incoming_tx = inner.incoming_tx.clone();
                let task = tokio::spawn(
                    // this task contains the listener and the sender, dropping them upon abort()
                    async move {
                        let result = loop {
                            let (stream, peer_addr) = match listener.accept().await {
                                Ok(connection) => connection,
                                Err(error) => break Err(error),
                            };
                            let Ok(_) = incoming_tx.send(PendingAccept { stream: Some(stream), peer_addr }).await
                            else {
                                break Ok(());
                            };
                        };
                        info!(network::connection::ACCEPT_LOOP_STOPPED, local = local.to_string());
                        result
                    }
                    .instrument(debug_span!(network::connection::ACCEPT_LOOP,).into()),
                );

                tasks.insert(local, task);

                Ok(local)
            }
            .map(move |result| {
                let result = result.map_err(Arc::new);
                first_listener.send_if_modified(|first| {
                    if first.is_some() {
                        return false;
                    }
                    *first = Some(result.clone());
                    true
                });
                result.map_err(|error| std::io::Error::new(error.kind(), error))
            })
            .instrument(debug_span!(network::connection::LISTEN,).into()),
        )
    }

    /// NOTE: For now there is only one listener used in the tokio implementation so we don't need
    /// to use the _listener_addr.
    fn accept(&self, _listener_addr: SocketAddr) -> BoxFuture<'static, std::io::Result<(Peer, ConnectionId)>> {
        let inner = self.inner.clone();

        Box::pin(
            async move {
                let pending = tokio::select! {
                    biased;
                    _ = inner.shutdown.cancelled() => None,
                    pending = async {
                        let mut rx = inner.incoming_rx.lock().await;
                        rx.recv().await
                    } => pending,
                };
                let (stream, peer_addr) = pending
                    .ok_or_else(|| {
                        std::io::Error::new(std::io::ErrorKind::BrokenPipe, "connection listener shut down")
                    })?
                    .into_parts()
                    .ok_or_else(|| std::io::Error::other("pending accept lost its socket"))?;

                debug!(network::connection::ACCEPTED, peer_addr = peer_addr.to_string());
                // A dual-stack listener on `[::]` reports IPv4 clients as IPv4-mapped IPv6 addresses, which `Peer`
                // does not accept; the client is the IPv4 peer.
                let peer_addr = SocketAddr::new(peer_addr.ip().to_canonical(), peer_addr.port());
                let peer = Peer::try_from(peer_addr)
                    .map_err(|err| std::io::Error::new(std::io::ErrorKind::InvalidInput, err))?;
                let id = inner.connections.lock().add_connection(Connection::new(stream, inner.read_buf_size)?);
                Ok((peer, id))
            }
            .instrument(debug_span!(network::connection::ACCEPT,).into()),
        )
    }

    fn connect(&self, peer: Peer, timeout: Duration) -> BoxFuture<'static, std::io::Result<ConnectionId>> {
        Box::pin(
            connect(peer, self.inner.clone(), timeout).instrument(debug_span!(network::connection::CONNECT,).into()),
        )
    }

    fn send(&self, conn: ConnectionId, data: NonEmptyBytes) -> BoxFuture<'static, std::io::Result<()>> {
        let resource = self.inner.clone();
        Box::pin(
            async move {
                let len = data.len().get() as u64;
                let (writer, cancel) = {
                    let connections = resource.connections.lock();
                    let connection = connections
                        .get(&conn)
                        .ok_or_else(|| std::io::Error::other(format!("connection {conn} not found for send")))?;
                    (connection.writer.clone(), connection.cancel.clone())
                };
                tokio::select! {
                    biased;
                    _ = cancel.cancelled() => Err(connection_closed()),
                    result = tokio::time::timeout(Duration::from_secs(100), async {
                        let mut guard = writer.lock().await;
                        let Some(half) = guard.half.as_mut() else {
                            return Err(connection_closed());
                        };
                        half.write_all(&data).await?;
                        Ok::<(), std::io::Error>(())
                    }) => result?,
                }?;
                if let Some(connection) = resource.connections.lock().get_mut(&conn) {
                    connection.bytes_sent += len;
                }
                Ok(())
            }
            .instrument(debug_span!(network::connection::SEND,).into()),
        )
    }

    fn recv(&self, conn: ConnectionId, bytes: NonZeroUsize) -> BoxFuture<'static, std::io::Result<NonEmptyBytes>> {
        let resource = self.inner.clone();
        Box::pin(
            async move {
                let (reader, cancel) = {
                    let connections = resource.connections.lock();
                    let connection = connections
                        .get(&conn)
                        .ok_or_else(|| std::io::Error::other(format!("connection {conn} not found for recv")))?;
                    (connection.reader.clone(), connection.cancel.clone())
                };
                let out = tokio::select! {
                    biased;
                    _ = cancel.cancelled() => Err(connection_closed()),
                    result = async {
                        let mut guard = reader.lock().await;
                        let (socket, buf) = &mut *guard;
                        buf.reserve(bytes.get() - buf.remaining().min(bytes.get()));
                        while buf.remaining() < bytes.get() {
                            if socket.read_buf(buf).await? == 0 {
                                return Err(std::io::ErrorKind::UnexpectedEof.into());
                            };
                        }
                        #[expect(clippy::expect_used)]
                        let out: NonEmptyBytes =
                            buf.copy_to_bytes(bytes.get()).try_into().expect("guaranteed by NonZeroUsize");
                        drop(guard);
                        Ok(out)
                    } => result,
                }?;
                if let Some(connection) = resource.connections.lock().get_mut(&conn) {
                    connection.bytes_recv += out.len().get() as u64;
                }
                Ok(out)
            }
            .instrument(debug_span!(network::connection::RECV,).into()),
        )
    }

    fn local_addr(&self, conn: ConnectionId) -> BoxFuture<'static, std::io::Result<SocketAddr>> {
        let resource = self.inner.clone();
        Box::pin(async move {
            resource
                .connections
                .lock()
                .get(&conn)
                .map(|connection| connection.local_addr())
                .ok_or_else(|| std::io::Error::other(format!("connection {conn} not found for local_addr")))
        })
    }

    fn close(&self, conn: ConnectionId) -> BoxFuture<'static, std::io::Result<()>> {
        let resource = self.inner.clone();
        Box::pin(
            async move {
                // Stay in the map until in-flight send and recv drop the socket. `reset` looks
                // the id up there. Linger is set before that wait, so a FIN is not queued if
                // `reset` removes the id and this task is the last to drop the halves.
                let (writer, reader, cancel) = {
                    let guard = resource.connections.lock();
                    let connection = guard
                        .get(&conn)
                        .ok_or_else(|| std::io::Error::other(format!("connection {conn} not found for close")))?;
                    // Linger could not be set. Leave the id so a later close can try again.
                    // Removing it here would close the socket with a FIN.
                    connection.abort()?;
                    (Arc::clone(&connection.writer), Arc::clone(&connection.reader), connection.cancel.clone())
                };
                #[cfg(test)]
                {
                    // The slot belongs to this provider. Another test's connections start
                    // at the same id, so a process-wide park let that close take the wait.
                    let park = {
                        let mut slot = resource.close_park.lock();
                        if slot.as_ref().is_some_and(|park| park.conn == conn) { slot.take() } else { None }
                    };
                    if let Some(park) = park {
                        park.entered.notify_one();
                        let _ = park.release.await;
                    }
                }
                cancel.cancel();
                // Send or recv drops its guard when it observes the cancel. Dropping the write
                // half would shut the socket down and queue a FIN; `SO_LINGER` 0 does not stop
                // that shutdown. Forget the half so only the last close of the fd runs, and
                // that close aborts.
                release_socket(&writer, &reader).await;
                resource.connections.lock().remove(&conn);
                Ok(())
            }
            .instrument(debug_span!(network::connection::CLOSE,).into()),
        )
    }

    fn reset(&self, conn: ConnectionId) -> BoxFuture<'static, std::io::Result<()>> {
        let resource = self.inner.clone();
        Box::pin(
            async move {
                let connection = {
                    let mut guard = resource.connections.lock();
                    let connection = guard
                        .remove(&conn)
                        .ok_or_else(|| std::io::Error::other(format!("connection {conn} not found for reset")))?;
                    if let Err(err) = connection.abort() {
                        guard.insert(conn, connection);
                        return Err(err);
                    }
                    connection
                };
                connection.cancel.cancel();
                release_socket(&connection.writer, &connection.reader).await;
                drop(connection);
                Ok(())
            }
            .instrument(debug_span!(network::connection::CLOSE,).into()),
        )
    }
}

/// Local struct holding a pending accepted connection
/// until it is picked up by an accept call and added to the list of connections.
struct PendingAccept {
    stream: Option<TcpStream>,
    peer_addr: SocketAddr,
}

impl PendingAccept {
    fn into_parts(mut self) -> Option<(TcpStream, SocketAddr)> {
        let stream = self.stream.take()?;
        Some((stream, self.peer_addr))
    }
}

impl Drop for PendingAccept {
    fn drop(&mut self) {
        // The handshake is already done. A plain drop closes with a FIN.
        if let Some(stream) = self.stream.take() {
            let _ = socket2::SockRef::from(&stream).set_linger(Some(Duration::ZERO));
        }
    }
}

/// Dial `addr`, binding to the listen port when that is enabled.
///
/// A bind the listen socket will not share falls back to an ephemeral port.
async fn connect_stream(resource: &Inner, addr: SocketAddr) -> std::io::Result<TcpStream> {
    // A socket of the listen address's family cannot reach a peer of the other family, so those connections use an
    // ephemeral port.
    if let Some(local) = resource
        .bind_outbound_to_listen_port
        .then(|| *resource.outbound_bind.lock())
        .flatten()
        .filter(|local| local.is_ipv4() == addr.is_ipv4())
    {
        match connect_bound(local, addr).await {
            Ok(stream) => return Ok(stream),
            Err(err) if local_bind_rejected(&err) => {}
            Err(err) => return Err(err),
        }
    }
    dial(addr).await
}

#[cfg(not(test))]
async fn dial(addr: SocketAddr) -> std::io::Result<TcpStream> {
    TcpStream::connect(addr).await
}

/// Dial `addr` with a small `SO_SNDBUF`, set before connect so Windows honors it.
#[cfg(test)]
async fn dial(addr: SocketAddr) -> std::io::Result<TcpStream> {
    let socket = match addr {
        SocketAddr::V4(_) => tokio::net::TcpSocket::new_v4()?,
        SocketAddr::V6(_) => tokio::net::TcpSocket::new_v6()?,
    };
    socket2::SockRef::from(&socket).set_send_buffer_size(8 * 1024)?;
    socket.connect(addr).await
}

fn local_bind_rejected(err: &std::io::Error) -> bool {
    matches!(
        err.kind(),
        std::io::ErrorKind::AddrInUse | std::io::ErrorKind::AddrNotAvailable | std::io::ErrorKind::PermissionDenied
    )
}

/// Connect `remote` from a socket bound to `local`.
///
/// Both this socket and the listener set `SO_REUSEADDR` before bind, which is what lets
/// Windows share the listen port. Unix also sets `SO_REUSEPORT`; Windows has no such option.
async fn connect_bound(local: SocketAddr, remote: SocketAddr) -> std::io::Result<TcpStream> {
    let socket = match local {
        SocketAddr::V4(_) => tokio::net::TcpSocket::new_v4()?,
        SocketAddr::V6(_) => tokio::net::TcpSocket::new_v6()?,
    };
    socket.set_reuseaddr(true)?;
    #[cfg(unix)]
    socket.set_reuseport(true)?;
    #[cfg(test)]
    socket2::SockRef::from(&socket).set_send_buffer_size(8 * 1024)?;
    socket.bind(local)?;
    socket.connect(remote).await
}

#[cfg(test)]
struct ClosePark {
    conn: ConnectionId,
    entered: Arc<tokio::sync::Notify>,
    release: tokio::sync::oneshot::Receiver<()>,
}

/// Drop both halves without `shutdown(Write)`.
///
/// `OwnedWriteHalf`'s destructor sends a FIN, and that path ignores `SO_LINGER`.
/// Forgetting the half leaves the abort to the last close of the socket.
async fn release_socket(writer: &AsyncMutex<WriteHalf>, reader: &AsyncMutex<(OwnedReadHalf, BytesMut)>) {
    {
        let mut guard = writer.lock().await;
        if let Some(half) = guard.half.take() {
            half.forget();
        }
    }
    let _reader = reader.lock().await;
}

fn connection_closed() -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::BrokenPipe, "connection closed")
}

/// Binds a TCP listener to the specified address with
/// `SO_REUSEADDR` enabled.
fn bind_address(addr: SocketAddr) -> std::io::Result<TcpListener> {
    let domain = match addr {
        SocketAddr::V4(_) => Domain::IPV4,
        SocketAddr::V6(_) => Domain::IPV6,
    };

    let socket = Socket::new(domain, Type::STREAM, None)?;

    // Allow rebinding to a port that was recently used (e.g., still in TIME_WAIT).
    // On Windows this is also what lets an outbound socket bind to the same port.
    socket.set_reuse_address(true)?;
    #[cfg(unix)]
    socket.set_reuse_port(true)?;

    socket.bind(&addr.into())?;
    socket.listen(1024)?;

    socket.set_nonblocking(true)?;
    TcpListener::from_std(socket.into())
}

#[cfg(test)]
mod tests {
    use std::net::IpAddr;

    use bytes::Bytes;
    use tokio::{task::JoinHandle, time::timeout};

    use super::*;

    #[tokio::test]
    async fn connect_to_a_server() -> anyhow::Result<()> {
        // Start a TCP listener that echoes "pong" when it receives "ping".
        let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let addr = listener.local_addr()?;
        let server: JoinHandle<std::io::Result<()>> = tokio::spawn(async move {
            let (mut stream, _peer) = listener.accept().await?;

            let mut buf = [0u8; 4];
            stream.read_exact(&mut buf).await?;
            assert_eq!(&buf, b"ping");

            stream.write_all(b"pong").await?;
            Ok(())
        });

        // Use TokioConnections to connect to the listener.
        let connections = TokioConnections::new(1024);
        let connection_id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        connections.send(connection_id, non_empty(b"ping")).await?;
        let reply = connections.recv(connection_id, const { NonZeroUsize::new(4).unwrap() }).await?;
        assert_eq!(reply.as_ref(), b"pong");

        connections.close(connection_id).await?;
        server.await.expect("server task panicked")?;

        Ok(())
    }

    /// A peer that stops reading must not keep `close` behind `write_all` for the send budget.
    ///
    /// Windows overlapped loopback completes the write without `SO_SNDBUF` backpressure, so
    /// `write_all` does not block there. `close_interrupts_a_blocked_recv` covers that case.
    #[cfg(not(windows))]
    #[tokio::test]
    async fn close_interrupts_a_blocked_send() -> anyhow::Result<()> {
        // The receive window is fixed at listen time. Setting it on the accepted socket is too
        // late: Windows has already advertised the default window and will take the whole write.
        let listener = listener_with_small_recv_window()?;
        let addr = listener.local_addr()?;
        let server = tokio::spawn(async move {
            let (stream, _) = listener.accept().await?;
            let _held = stream;
            std::future::pending::<std::io::Result<()>>().await
        });

        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        let sending = connections.clone();
        let payload: NonEmptyBytes = Bytes::from(vec![0u8; 1024 * 1024]).try_into().expect("non-empty");
        let send = tokio::spawn(async move { sending.send(id, payload).await });

        tokio::time::sleep(Duration::from_millis(50)).await;
        assert!(!send.is_finished(), "send should block once the peer stops reading");

        timeout(Duration::from_secs(1), connections.close(id)).await??;
        let send_result = timeout(Duration::from_secs(1), send).await??;
        assert_eq!(send_result.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);

        server.abort();
        Ok(())
    }

    /// A peer that sends nothing must not keep `close` behind a blocked read.
    ///
    /// This is the Windows stand-in for `close_interrupts_a_blocked_send`: a loopback read with
    /// no payload does block, and `close` must still return.
    #[tokio::test]
    async fn close_interrupts_a_blocked_recv() -> anyhow::Result<()> {
        let (connections, id, server) = peer_that_sends_nothing().await?;
        let reading = connections.clone();
        let recv = tokio::spawn(async move { reading.recv(id, const { NonZeroUsize::new(1).unwrap() }).await });

        tokio::time::sleep(Duration::from_millis(20)).await;
        assert!(!recv.is_finished(), "recv should wait for a byte that never arrives");

        timeout(Duration::from_secs(1), connections.close(id)).await??;
        let recv_result = timeout(Duration::from_secs(1), recv).await??;
        assert_eq!(recv_result.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);

        server.abort();
        Ok(())
    }

    /// A peer that sends nothing must not keep `reset` behind a blocked read.
    #[tokio::test]
    async fn reset_interrupts_a_blocked_recv() -> anyhow::Result<()> {
        let (connections, id, server) = peer_that_sends_nothing().await?;
        let reading = connections.clone();
        let recv = tokio::spawn(async move { reading.recv(id, const { NonZeroUsize::new(1).unwrap() }).await });

        tokio::time::sleep(Duration::from_millis(20)).await;
        assert!(!recv.is_finished(), "recv should wait for a byte that never arrives");

        timeout(Duration::from_secs(1), connections.reset(id)).await??;
        let recv_result = timeout(Duration::from_secs(1), recv).await??;
        assert_eq!(recv_result.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);

        server.abort();
        Ok(())
    }

    /// `close` leaves the id in the map until in-flight IO drops the socket, and both paths abort.
    ///
    /// The peer must not observe a graceful end. A FIN would deliver the blocked payload once
    /// the window opens. An abort discards it.
    #[cfg(not(windows))]
    #[tokio::test]
    async fn reset_reaches_a_connection_close_is_shutting_down() -> anyhow::Result<()> {
        struct ClearPark(Arc<Inner>);
        impl Drop for ClearPark {
            fn drop(&mut self) {
                *self.0.close_park.lock() = None;
            }
        }

        let listener = listener_with_small_recv_window()?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (stream, _) = listener.accept().await?;
            peer_tx.send(stream).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            std::future::pending::<std::io::Result<()>>().await
        });

        let connections = TokioConnections::new(1024);
        let _clear = ClearPark(Arc::clone(&connections.inner));
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        let mut peer = timeout(Duration::from_secs(1), peer_rx).await?.map_err(|_| anyhow::anyhow!("peer vanished"))?;
        let sending = connections.clone();
        let payload: NonEmptyBytes = Bytes::from(vec![0u8; 1024 * 1024]).try_into().expect("non-empty");
        let send = tokio::spawn(async move { sending.send(id, payload).await });

        tokio::time::sleep(Duration::from_millis(50)).await;
        assert!(!send.is_finished(), "send should block once the peer stops reading");

        let entered = Arc::new(tokio::sync::Notify::new());
        let (release_tx, release_rx) = tokio::sync::oneshot::channel();
        *connections.inner.close_park.lock() =
            Some(ClosePark { conn: id, entered: Arc::clone(&entered), release: release_rx });
        let arrived = entered.notified();
        let closing = connections.clone();
        let close = tokio::spawn(async move { closing.close(id).await });
        timeout(Duration::from_secs(1), arrived).await?;
        assert!(connections.local_addr(id).await.is_ok(), "close still holds the id");

        let resetting = connections.clone();
        let reset = tokio::spawn(async move { resetting.reset(id).await });
        release_tx.send(()).map_err(|_| anyhow::anyhow!("close is waiting"))?;
        timeout(Duration::from_secs(1), reset).await??.expect("reset finds the socket close is holding");
        timeout(Duration::from_secs(1), close).await???;
        let send_result = timeout(Duration::from_secs(1), send).await??;
        assert_eq!(send_result.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);

        let mut buf = vec![0u8; 64 * 1024];
        timeout(Duration::from_secs(1), async {
            let mut got = 0usize;
            loop {
                match peer.read(&mut buf).await {
                    Ok(0) => anyhow::bail!("peer saw a graceful end after {got} bytes"),
                    Ok(n) => {
                        got += n;
                        if got > 64 * 1024 {
                            anyhow::bail!("the blocked payload was delivered ({got} bytes)");
                        }
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset && got <= 64 * 1024 => {
                        return Ok(());
                    }
                    Err(err) => return Err(err.into()),
                }
            }
        })
        .await??;

        server.abort();
        Ok(())
    }

    /// An open window must still end in RST. A FIN is `Ok(0)` on the peer's read.
    async fn idle_peer_sees_reset(close: bool) -> anyhow::Result<()> {
        let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await?;
            peer_tx.send(()).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            let mut buf = [0u8; 32];
            stream.read(&mut buf).await
        });
        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        timeout(Duration::from_secs(1), peer_rx).await??;
        let done = if close { connections.close(id) } else { connections.reset(id) };
        timeout(Duration::from_secs(1), done).await??;
        let read = timeout(Duration::from_secs(1), server).await?.map_err(|err| anyhow::anyhow!("{err}"))?;
        match read {
            Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => Ok(()),
            Ok(0) => anyhow::bail!("peer saw a graceful end"),
            Ok(n) => anyhow::bail!("peer read {n} bytes"),
            Err(err) => Err(err.into()),
        }
    }

    #[tokio::test]
    async fn reset_aborts_an_idle_connection() -> anyhow::Result<()> {
        idle_peer_sees_reset(false).await
    }

    #[tokio::test]
    async fn close_aborts_an_idle_connection() -> anyhow::Result<()> {
        idle_peer_sees_reset(true).await
    }

    /// Shutdown drops every connection. That drop must abort, or the peer sees a FIN.
    #[tokio::test]
    async fn shutdown_aborts_an_idle_connection() -> anyhow::Result<()> {
        let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await?;
            peer_tx.send(()).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            let mut buf = [0u8; 32];
            stream.read(&mut buf).await
        });
        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        timeout(Duration::from_secs(1), peer_rx).await??;
        let _ = id;
        timeout(Duration::from_secs(1), connections.shutdown()).await?;
        let read = timeout(Duration::from_secs(1), server).await?.map_err(|err| anyhow::anyhow!("{err}"))?;
        match read {
            Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => Ok(()),
            Ok(0) => anyhow::bail!("peer saw a graceful end"),
            Ok(n) => anyhow::bail!("peer read {n} bytes"),
            Err(err) => Err(err.into()),
        }
    }

    /// `set_linger` on the duplicate fails. `abort` must return, not lock `linger` again,
    /// and the connected socket still has to be reset.
    #[cfg(unix)]
    #[tokio::test]
    async fn close_resets_when_the_duplicate_rejects_linger() -> anyhow::Result<()> {
        let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await?;
            peer_tx.send(()).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            let mut buf = [0u8; 8];
            stream.read(&mut buf).await
        });
        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        timeout(Duration::from_secs(1), peer_rx).await??;
        connections.inner.connections.lock().get(&id).expect("connected").install_unusable_duplicate()?;

        timeout(Duration::from_secs(1), connections.close(id)).await??;
        let read = timeout(Duration::from_secs(1), server).await?.map_err(|err| anyhow::anyhow!("{err}"))?;
        match read {
            Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => Ok(()),
            Ok(0) => anyhow::bail!("peer saw a graceful end"),
            Ok(n) => anyhow::bail!("peer read {n} bytes"),
            Err(err) => Err(err.into()),
        }
    }

    /// Dropping the provider is the last chance to abort. A spare socket that rejects
    /// linger must not stop the connected socket from being reset.
    #[cfg(unix)]
    #[tokio::test]
    async fn dropping_the_provider_resets_when_the_duplicate_rejects_linger() -> anyhow::Result<()> {
        let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await?;
            peer_tx.send(()).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            let mut buf = [0u8; 8];
            stream.read(&mut buf).await
        });
        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        timeout(Duration::from_secs(1), peer_rx).await??;
        connections.inner.connections.lock().get(&id).expect("connected").install_unusable_duplicate()?;
        drop(connections);

        let read = timeout(Duration::from_secs(1), server).await?.map_err(|err| anyhow::anyhow!("{err}"))?;
        match read {
            Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => Ok(()),
            Ok(0) => anyhow::bail!("peer saw a graceful end"),
            Ok(n) => anyhow::bail!("peer read {n} bytes"),
            Err(err) => Err(err.into()),
        }
    }

    /// Shutdown must abort a socket the accept loop has taken and nobody has accepted yet.
    /// Dropping that socket sends a FIN.
    #[tokio::test]
    async fn shutdown_resets_an_accepted_socket_still_in_the_queue() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let addr = connections.listen(SocketAddr::from(([127, 0, 0, 1], 0))).await?;
        let mut clients = Vec::new();
        for _ in 0..129 {
            clients.push(TcpStream::connect(addr).await?);
            tokio::task::yield_now().await;
        }
        timeout(Duration::from_secs(2), connections.shutdown()).await?;
        for client in &mut clients {
            let mut buf = [0u8; 8];
            match timeout(Duration::from_secs(1), client.read(&mut buf)).await? {
                Ok(0) => anyhow::bail!("peer saw a graceful end"),
                Ok(n) => anyhow::bail!("peer read {n} bytes"),
                Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => {}
                Err(err) => return Err(err.into()),
            }
        }
        Ok(())
    }

    /// A send holds the only way to set linger. Shutdown waits for that half and still aborts.
    /// Dropping the connection on the failed try would send a FIN.
    #[cfg(not(windows))]
    #[tokio::test]
    async fn shutdown_aborts_while_a_send_holds_the_write_half() -> anyhow::Result<()> {
        let listener = listener_with_small_recv_window()?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (stream, _) = listener.accept().await?;
            peer_tx.send(stream).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            std::future::pending::<std::io::Result<()>>().await
        });

        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        let mut peer = timeout(Duration::from_secs(1), peer_rx).await?.map_err(|_| anyhow::anyhow!("peer vanished"))?;
        connections.inner.connections.lock().get(&id).expect("connected").discard_duplicate();
        let sending = connections.clone();
        let payload: NonEmptyBytes = Bytes::from(vec![0u8; 1024 * 1024]).try_into().expect("non-empty");
        let send = tokio::spawn(async move { sending.send(id, payload).await });
        tokio::time::sleep(Duration::from_millis(50)).await;
        assert!(!send.is_finished(), "send should block once the peer stops reading");

        timeout(Duration::from_secs(2), connections.shutdown()).await?;
        assert!(connections.local_addr(id).await.is_err(), "shutdown drops the id once linger is set");
        let mut buf = vec![0u8; 64 * 1024];
        let mut got = 0usize;
        timeout(Duration::from_secs(1), async {
            loop {
                match peer.read(&mut buf).await {
                    Ok(0) => anyhow::bail!("peer saw a graceful end after {got} bytes"),
                    Ok(n) => {
                        got += n;
                        if got > 64 * 1024 {
                            anyhow::bail!("peer read {got} bytes without a reset");
                        }
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => return Ok(()),
                    Err(err) => return Err(err.into()),
                }
            }
        })
        .await??;
        send.abort();
        let _ = send.await;
        server.abort();
        Ok(())
    }

    /// Linger could not be set while a send holds the write half. The id stays, and a later
    /// close still aborts. Dropping the socket on the failed close would send a FIN.
    #[cfg(not(windows))]
    #[tokio::test]
    async fn close_keeps_the_id_when_linger_cannot_be_set() -> anyhow::Result<()> {
        let listener = listener_with_small_recv_window()?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (stream, _) = listener.accept().await?;
            peer_tx.send(stream).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            std::future::pending::<std::io::Result<()>>().await
        });

        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        let mut peer = timeout(Duration::from_secs(1), peer_rx).await?.map_err(|_| anyhow::anyhow!("peer vanished"))?;
        connections.inner.connections.lock().get(&id).expect("connected").discard_duplicate();
        let sending = connections.clone();
        let payload: NonEmptyBytes = Bytes::from(vec![0u8; 1024 * 1024]).try_into().expect("non-empty");
        let send = tokio::spawn(async move { sending.send(id, payload).await });
        tokio::time::sleep(Duration::from_millis(50)).await;
        assert!(!send.is_finished(), "send should block once the peer stops reading");

        let failed = timeout(Duration::from_secs(1), connections.close(id)).await?;
        assert!(failed.is_err(), "close cannot abort while the write half is busy and no duplicate is left");
        assert!(connections.local_addr(id).await.is_ok(), "the id stays until linger is set");

        send.abort();
        let _ = send.await;
        timeout(Duration::from_secs(1), connections.close(id)).await??;
        let mut buf = vec![0u8; 64 * 1024];
        let mut got = 0usize;
        timeout(Duration::from_secs(1), async {
            loop {
                match peer.read(&mut buf).await {
                    Ok(0) => anyhow::bail!("peer saw a graceful end after {got} bytes"),
                    Ok(n) => {
                        got += n;
                        if got > 64 * 1024 {
                            anyhow::bail!("peer read {got} bytes without a reset");
                        }
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => return Ok(()),
                    Err(err) => return Err(err.into()),
                }
            }
        })
        .await??;
        server.abort();
        Ok(())
    }

    /// `reset` waits for the write half, then forgets it. Dropping that wait while the half
    /// is still held must abort too. The half's destructor would otherwise queue a FIN.
    #[tokio::test]
    async fn reset_dropped_while_the_write_half_is_held_still_aborts() -> anyhow::Result<()> {
        let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let addr = listener.local_addr()?;
        let (peer_tx, peer_rx) = tokio::sync::oneshot::channel();
        let server = tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await?;
            peer_tx.send(()).map_err(|_| std::io::Error::other("test dropped the peer"))?;
            let mut buf = [0u8; 32];
            stream.read(&mut buf).await
        });

        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        timeout(Duration::from_secs(1), peer_rx).await??;
        let writer = connections.inner.connections.lock().get(&id).expect("connected").writer.clone();
        let (held_tx, held_rx) = tokio::sync::oneshot::channel();
        let holder = tokio::spawn(async move {
            let _guard = writer.lock().await;
            held_tx.send(()).ok();
            std::future::pending::<()>().await;
        });
        timeout(Duration::from_secs(1), held_rx).await?.map_err(|_| anyhow::anyhow!("lock was not taken"))?;

        let resetting = connections.clone();
        let reset = tokio::spawn(async move { resetting.reset(id).await });
        tokio::time::sleep(Duration::from_millis(20)).await;
        assert!(!reset.is_finished(), "reset waits while the write half is held");
        reset.abort();
        let _ = reset.await;
        holder.abort();
        let _ = holder.await;

        let read = timeout(Duration::from_secs(1), server).await?.map_err(|err| anyhow::anyhow!("{err}"))?;
        match read {
            Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => Ok(()),
            Ok(0) => anyhow::bail!("peer saw a graceful end"),
            Ok(n) => anyhow::bail!("peer read {n} bytes"),
            Err(err) => Err(err.into()),
        }
    }

    #[tokio::test]
    async fn outbound_connect_binds_the_listen_port() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let listen = connections.listen(SocketAddr::from(([127, 0, 0, 1], 0))).await?;
        let (id, _accepted) = connect_elsewhere(&connections).await?;
        let local = connections.local_addr(id).await?;
        assert_eq!(local, SocketAddr::new(listen.ip(), listen.port()));
        connections.close(id).await?;
        Ok(())
    }

    #[tokio::test]
    async fn outbound_connect_can_use_an_ephemeral_port() -> anyhow::Result<()> {
        let connections = TokioConnections::with_bind_outbound_to_listen_port(1024, false);
        let listen = connections.listen(SocketAddr::from(([127, 0, 0, 1], 0))).await?;
        let (id, _accepted) = connect_elsewhere(&connections).await?;
        let local = connections.local_addr(id).await?;
        assert_ne!(local.port(), listen.port());
        connections.close(id).await?;
        Ok(())
    }

    #[tokio::test]
    async fn outbound_connect_reaches_the_other_address_family() -> anyhow::Result<()> {
        let Ok(v6_listener) = TcpListener::bind(("::1", 0)).await else {
            eprintln!("skipping address family test; no IPv6 loopback");
            return Ok(());
        };
        let v6_remote = v6_listener.local_addr()?;
        let v4_listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let v4_remote = v4_listener.local_addr()?;

        for (listen, listener, remote) in [
            (SocketAddr::from(([127, 0, 0, 1], 0)), v6_listener, v6_remote),
            (SocketAddr::from((std::net::Ipv6Addr::LOCALHOST, 0)), v4_listener, v4_remote),
        ] {
            let connections = TokioConnections::new(1024);
            connections.listen(listen).await?;
            let accept = tokio::spawn(async move { listener.accept().await.map(|(stream, _)| stream) });
            let id = connections.connect(Peer::try_from(remote)?, Duration::from_secs(1)).await?;
            accept.await??;
            assert_eq!(connections.local_addr(id).await?.is_ipv4(), remote.is_ipv4());
            connections.close(id).await?;
        }
        Ok(())
    }

    #[tokio::test]
    async fn dual_stack_listener_accepts_an_ipv4_client() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let listen_addr = SocketAddr::from((std::net::Ipv6Addr::UNSPECIFIED, 0));
        let Ok(addr) = connections.listen(listen_addr).await else {
            eprintln!("skipping dual-stack test; cannot listen on [::]");
            return Ok(());
        };
        let client = TcpStream::connect(("127.0.0.1", addr.port())).await;
        // `[::]` is IPv6-only where net.ipv6.bindv6only=1, and on Windows.
        let Ok(client) = client else {
            eprintln!("skipping dual-stack test; the [::] listener does not accept IPv4");
            return Ok(());
        };
        let (peer, id) = timeout(Duration::from_secs(1), connections.accept(listen_addr)).await??;
        assert_eq!(peer, Peer::try_from(client.local_addr()?)?);
        connections.close(id).await?;
        Ok(())
    }

    async fn connect_elsewhere(connections: &TokioConnections) -> anyhow::Result<(ConnectionId, TcpStream)> {
        let remote_listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let remote = remote_listener.local_addr()?;
        let accept = tokio::spawn(async move { remote_listener.accept().await.map(|(stream, _)| stream) });
        let id = connections.connect(Peer::try_from(remote)?, Duration::from_secs(1)).await?;
        let accepted = accept.await??;
        Ok((id, accepted))
    }

    #[tokio::test]
    async fn wildcard_listen() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let listen_addr = SocketAddr::from(([0, 0, 0, 0], 0));
        let addr = connections.listen(listen_addr).await?;
        // this is needed because we’ll want to bind to wildcard, not to some interface address, for outgoing
        assert_eq!(addr.ip(), IpAddr::from([0, 0, 0, 0]));
        Ok(())
    }

    #[tokio::test]
    async fn bind_and_accept_a_client_connection() -> anyhow::Result<()> {
        // Create a TokioConnections instance and bind a TCP listener
        // to an ephemeral port.
        let connections = TokioConnections::new(1024);

        let listen_addr = SocketAddr::from(([127, 0, 0, 1], 0));
        let addr = connections.listen(listen_addr).await?;

        // Start a client that connects to the listener and
        // sends "hello", expecting "world" in response. Close aborts, so the
        // client reads those bytes before the reset arrives.
        let (got_tx, got_rx) = tokio::sync::oneshot::channel();
        let client: JoinHandle<std::io::Result<()>> = tokio::spawn(async move {
            let mut stream = TcpStream::connect(addr).await?;
            stream.write_all(b"hello").await?;

            let mut buf = [0u8; 5];
            stream.read_exact(&mut buf).await?;
            assert_eq!(&buf, b"world");
            got_tx.send(()).map_err(|_| std::io::Error::other("test dropped the handshake"))?;

            let mut extra = [0u8; 1];
            match stream.read(&mut extra).await {
                Err(err) if err.kind() == std::io::ErrorKind::ConnectionReset => Ok(()),
                Ok(0) => Err(std::io::Error::other("peer saw a graceful end")),
                Ok(_) => Err(std::io::Error::other("peer read past the reply")),
                Err(err) => Err(err),
            }
        });

        // Receive "hello" from the client and respond with "world".
        let connection_id = timeout(Duration::from_secs(1), connections.accept(listen_addr)).await??.1;
        let result = connections.recv(connection_id, const { NonZeroUsize::new(5).unwrap() }).await?;
        assert_eq!(result.as_ref(), b"hello");

        connections.send(connection_id, non_empty(b"world")).await?;
        timeout(Duration::from_secs(1), got_rx).await?.map_err(|_| anyhow::anyhow!("client did not read the reply"))?;
        connections.close(connection_id).await?;

        client.await.expect("client task panicked")?;
        Ok(())
    }

    #[tokio::test]
    async fn shutdown_releases_listener() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let addr = connections.listen(SocketAddr::from(([127, 0, 0, 1], 0))).await?;

        assert!(connections.shutdown().await.is_empty());

        let listener = TcpListener::bind(addr).await?;
        assert_eq!(listener.local_addr()?, addr);
        Ok(())
    }

    #[tokio::test]
    async fn shutdown_rejects_new_listeners() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let address = SocketAddr::from(([127, 0, 0, 1], 0));
        let listening = connections.listen(address);

        assert!(connections.shutdown().await.is_empty());

        assert_eq!(listening.await.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);
        assert_eq!(connections.listen(address).await.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);
        assert!(connections.inner.tasks.lock().await.is_empty());
        Ok(())
    }

    #[tokio::test]
    async fn shutdown_unblocks_pending_accepts() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let addr = connections.listen(SocketAddr::from(([127, 0, 0, 1], 0))).await?;
        let mut accepting = connections.accept(addr);
        let mut waiting = connections.accept(addr);
        assert!(futures_util::poll!(&mut accepting).is_pending());
        assert!(futures_util::poll!(&mut waiting).is_pending());

        let (shutdown, accepted, waited) =
            timeout(Duration::from_secs(1), async { tokio::join!(connections.shutdown(), accepting, waiting) }).await?;
        assert!(shutdown.is_empty());
        assert_eq!(accepted.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);
        assert_eq!(waited.unwrap_err().kind(), std::io::ErrorKind::BrokenPipe);

        let error = timeout(Duration::from_secs(1), connections.accept(addr)).await?.unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::BrokenPipe);
        let listener = TcpListener::bind(addr).await?;
        assert_eq!(listener.local_addr()?, addr);
        Ok(())
    }

    #[tokio::test]
    async fn shutdown_reports_all_listener_failures() -> anyhow::Result<()> {
        let connections = TokioConnections::new(1024);
        let messages = ["first listener failed", "second listener failed"];
        let tasks = [
            tokio::spawn(async move { panic!("{}", messages[0]) }),
            tokio::spawn(async move { panic!("{}", messages[1]) }),
            tokio::spawn(async { Err(std::io::Error::new(std::io::ErrorKind::ConnectionAborted, "accept failed")) }),
            tokio::spawn(async { Ok(()) }),
        ];
        for (port, task) in (1..).zip(tasks) {
            timeout(Duration::from_secs(1), async {
                while !task.is_finished() {
                    tokio::task::yield_now().await;
                }
            })
            .await?;
            connections.inner.tasks.lock().await.insert(SocketAddr::from(([127, 0, 0, 1], port)), task);
        }
        let address = connections.listen(SocketAddr::from(([127, 0, 0, 1], 0))).await?;

        let failures = connections.shutdown().await;
        assert_eq!(failures.len(), messages.len() + 1);
        for (failure, message) in failures.iter().zip(messages) {
            assert!(matches!(failure, ListenerError::Join(error) if error.is_panic()));
            assert!(failure.to_string().contains(message), "{failure}");
        }
        let ListenerError::Io(error) = &failures[messages.len()] else {
            panic!("expected a listener I/O error");
        };
        assert_eq!(error.kind(), std::io::ErrorKind::ConnectionAborted);
        assert_eq!(error.to_string(), "accept failed");
        let listener = TcpListener::bind(address).await?;
        assert_eq!(listener.local_addr()?, address);
        Ok(())
    }

    // HELPERS

    /// A connected peer that accepts and then sends no bytes.
    async fn peer_that_sends_nothing()
    -> anyhow::Result<(TokioConnections, ConnectionId, JoinHandle<std::io::Result<()>>)> {
        let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
        let addr = listener.local_addr()?;
        let server = tokio::spawn(async move {
            let (stream, _) = listener.accept().await?;
            let _held = stream;
            std::future::pending::<std::io::Result<()>>().await
        });
        let connections = TokioConnections::new(1024);
        let id = connections.connect(Peer::try_from(addr)?, Duration::from_secs(1)).await?;
        Ok((connections, id, server))
    }

    /// Listening socket whose accepted connections advertise an 8KiB receive window.
    #[cfg(not(windows))]
    fn listener_with_small_recv_window() -> std::io::Result<TcpListener> {
        let socket = socket2::Socket::new(socket2::Domain::IPV4, socket2::Type::STREAM, Some(socket2::Protocol::TCP))?;
        socket.set_recv_buffer_size(8 * 1024)?;
        socket.bind(&SocketAddr::from(([127, 0, 0, 1], 0)).into())?;
        socket.listen(16)?;
        socket.set_nonblocking(true)?;
        TcpListener::from_std(socket.into())
    }

    fn non_empty(data: &'static [u8]) -> NonEmptyBytes {
        Bytes::from_static(data).try_into().expect("test data must be non-empty")
    }
}
