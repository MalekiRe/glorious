#!/bin/sh
# End-to-end test suite for Glorious's production zero-color async runtime:
#   - Linux epoll + timerfd + eventfd reactor (std::reactor)
#   - Non-blocking zero-color std::net::Net + AsyncIo multiplexing
#   - Multi-threaded work-stealing executor + linear Task<T> (std::task)
#   - Zero-color polymorphism proof across run_inline / run_pool / run_net / run_host / run_reactor
#
# Respects GLORIOUS, GLORIOUS_LIBRARY, and GLORIOUS_RT environment variables.
set -eu

root=$(cd "$(dirname "$0")/../.." && pwd)
if [ -n "${GLORIOUS:-}" ]; then
    G="$GLORIOUS"
elif [ -x "$root/build/bootstrap/glorious2" ]; then
    G="$root/build/bootstrap/glorious2"
elif command -v glorious2-base >/dev/null 2>&1; then
    G=$(command -v glorious2-base)
elif command -v glorious2 >/dev/null 2>&1; then
    G=$(command -v glorious2)
else
    G="$root/build/bootstrap/glorious2"
fi
lib=${GLORIOUS_LIBRARY:-$root/library}
rt=${GLORIOUS_RT:-$root/compiler/runtime/libglorious_rt.a}

if [ ! -x "$G" ]; then
    echo "FAIL: compiler not found at $G" >&2
    exit 1
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/g2-async-suite-XXXXXX")
trap 'rm -rf "$work"' EXIT

if [ ! -f "$rt" ]; then
    rt="$work/libglorious_rt.a"
    GLORIOUS2="$G" GLORIOUS_LIBRARY="$lib" sh "$root/compiler/runtime/build.sh" "$rt"
fi

export GLORIOUS_LIBRARY="$lib"
export GLORIOUS_RT="$rt"

passed=0
failed=0
total=0

run_test() {
    name=$1
    src=$2
    total=$((total + 1))
    bin="$work/$name"
    printf "=== [%d] %s ===\n" "$total" "$name"
    if ! "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.comp.out" 2>"$work/$name.comp.err"; then
        echo "FAIL [compile]: $name"
        cat "$work/$name.comp.err" >&2
        failed=$((failed + 1))
        return 0
    fi
    if timeout 30s "$bin" >"$work/$name.run.out" 2>"$work/$name.run.err"; then
        cat "$work/$name.run.out"
        echo "PASS: $name"
        passed=$((passed + 1))
    else
        rc=$?
        echo "FAIL [run rc=$rc]: $name"
        cat "$work/$name.run.out" >&2
        cat "$work/$name.run.err" >&2
        failed=$((failed + 1))
    fi
}

run_compile_fail_test() {
    name=$1
    src=$2
    needle=$3
    total=$((total + 1))
    bin="$work/$name"
    printf "=== [%d] %s (expect compile error) ===\n" "$total" "$name"
    if "$G" native "$src" -o "$bin" --library "$lib" >"$work/$name.comp.out" 2>"$work/$name.comp.err"; then
        echo "FAIL [expected compile error]: $name unexpectedly succeeded"
        failed=$((failed + 1))
    elif grep -q "$needle" "$work/$name.comp.err"; then
        echo "PASS: $name (rejected as expected)"
        passed=$((passed + 1))
    else
        echo "FAIL [unexpected compile error]: $name"
        cat "$work/$name.comp.err" >&2
        failed=$((failed + 1))
    fi
}

# -----------------------------------------------------------------------------
# Test 1: Concurrent Timer Multiplexing (20 x 80ms < 300ms + 10 x 50ms std::time::Sleep)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t1_timers.glorious"
use std::reactor::{Reactor, AsyncSleep, AsyncIo, sleep_ms, run_async_tasks, monotonic_now_ns};
use std::time::{Sleep, Clock, Duration, sleep};
use std::net::{Net};
use std::vec::{Vec};

fn make_sleeper(id: i64) -> fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
    fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        sleep_ms(80u64);
        id * 10
    }
}

fn make_std_sleeper(id: i64) -> fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
    fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        sleep(Duration::from_millis(50u64));
        id + 100
    }
}

fn main() -> i64 {
    let t0 = monotonic_now_ns();
    let mut tasks = Vec::new();
    let mut i = 0;
    while({ i < 20 }) {
        Vec::push(&mut tasks, make_sleeper(i));
        i = i + 1
    };
    let results = run_async_tasks(tasks);
    let elapsed_ms = (monotonic_now_ns() - t0) / 1000000;
    let mut sum = 0;
    let mut ordered = true;
    let mut j = 0usize;
    while({ j < Vec::len(&results) }) {
        let v = *Vec::index(&results, j);
        if(v != (j as i64) * 10) { ordered = false } else { () };
        sum = sum + v;
        j = j + 1usize
    };

    let t1 = monotonic_now_ns();
    let mut std_tasks = Vec::new();
    let mut k = 0;
    while({ k < 10 }) {
        Vec::push(&mut std_tasks, make_std_sleeper(k));
        k = k + 1
    };
    let std_res = run_async_tasks(std_tasks);
    let std_ms = (monotonic_now_ns() - t1) / 1000000;
    let mut std_sum = 0;
    let mut m = 0usize;
    while({ m < Vec::len(&std_res) }) {
        std_sum = std_sum + *Vec::index(&std_res, m);
        m = m + 1usize
    };

    println(String::from("20x80ms_async_sleep: sum=") + sum.to_string().as_str() + " elapsed_ms=" + elapsed_ms.to_string().as_str());
    println(String::from("10x50ms_std_sleep: sum=") + std_sum.to_string().as_str() + " elapsed_ms=" + std_ms.to_string().as_str());
    if(ordered and { sum == 1900 } and { elapsed_ms >= 70 } and { elapsed_ms < 300 }
       and { std_sum == 1045 } and { std_ms >= 40 } and { std_ms < 250 }) { 0 } else { 1 }
}
EOF
run_test "t1_timers" "$work/t1_timers.glorious"

# -----------------------------------------------------------------------------
# Test 2: Real Concurrent Loopback TCP Echo Server (32 Concurrent Clients)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t2_tcp_echo32.glorious"
use std::reactor::{Reactor, AsyncSleep, AsyncIo, sleep_ms, spawn_fiber, run_reactor, monotonic_now_ns};
use std::time::{Sleep, Clock};
use std::net::{Net, TcpListener, TcpStream, SocketAddr, IpAddr, Ipv4Addr, Shutdown};
use std::thread::{AtomicInt, fetch_add, load, share};
use std::vec::{Vec};

fn handle_client(mut stream: TcpStream, served: AtomicInt) / {Net} {
    let mut alive = true;
    while({ alive }) {
        match(TcpStream::read(&mut stream, 4096usize)) {
            Ok(bytes) =>
                if(Vec::len(&bytes) == 0) {
                    alive = false
                } else {
                    match(TcpStream::write_all(&mut stream, &bytes)) {
                        Ok(_) => (),
                        Err(_) => alive = false
                    }
                },
            Err(_) => alive = false
        }
    };
    discard(TcpStream::shutdown(&stream, Shutdown::Both));
    discard(fetch_add(&served, 1))
}

fn spawn_client_handler(stream: TcpStream, served: AtomicInt) / {Reactor} {
    spawn_fiber(fn() / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        handle_client(stream, served)
    })
}

fn run_one_client(port: u16, id: i64, ok_count: AtomicInt) / {Net, AsyncSleep} {
    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), port);
    let mut s = match(TcpStream::connect_addr(addr)) {
        Err(_) => abort("connect failed"),
        Ok(stream) => stream
    };
    let mut round = 0;
    let mut all_ok = true;
    while({ round < 3 and { all_ok } }) {
        let msg = String::from("echo-client-") + id.to_string().as_str() + "-round-" + round.to_string().as_str();
        let expected = msg.as_bytes().to_vec();
        let n = Vec::len(&expected);
        sleep_ms(((id % 5) * 4 + 2) as u64);
        match(TcpStream::write_all(&mut s, &expected)) {
            Err(_) => all_ok = false,
            Ok(_) =>
                match(TcpStream::read_exact(&mut s, n)) {
                    Err(_) => all_ok = false,
                    Ok(got) =>
                        match(String::from_utf8(got)) {
                            Ok(echoed) => if(echoed.as_str() != msg.as_str()) { all_ok = false } else { () },
                            Err(_) => all_ok = false
                        }
                }
        };
        round = round + 1
    };
    discard(TcpStream::shutdown(&s, Shutdown::Both));
    if(all_ok) { discard(fetch_add(&ok_count, 1)) } else { () }
}

fn spawn_client_fiber(port: u16, id: i64, ok_count: AtomicInt) / {Reactor} {
    spawn_fiber(fn() / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        run_one_client(port, id, ok_count)
    })
}

fn main() -> i64 {
    let t0 = monotonic_now_ns();
    let served = AtomicInt::new(0);
    let ok_count = AtomicInt::new(0);
    let s1 = share(&served);
    let o1 = share(&ok_count);
    run_reactor(fn() / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let listener = match(TcpListener::bind("127.0.0.1:0")) {
            Ok(l) => l,
            Err(_) => abort("bind failed")
        };
        let port = match(TcpListener::local_addr(&listener)) {
            Ok(a) => SocketAddr::port(a),
            Err(_) => abort("local_addr failed")
        };
        let mut i = 0;
        while({ i < 32 }) {
            spawn_client_fiber(port, i, share(&o1));
            i = i + 1
        };
        let mut accepted = 0;
        while({ accepted < 32 }) {
            match(TcpListener::accept(&listener)) {
                Ok((stream, _peer)) =>
                    spawn_client_handler(stream, share(&s1));
                    accepted = accepted + 1,
                Err(_) => abort("accept failed")
            }
        }
    });
    let elapsed_ms = (monotonic_now_ns() - t0) / 1000000;
    let sc = load(&served);
    let oc = load(&ok_count);
    println(String::from("tcp_echo32: served=") + sc.to_string().as_str() + " ok=" + oc.to_string().as_str() + " elapsed_ms=" + elapsed_ms.to_string().as_str());
    if(sc == 32 and { oc == 32 } and { elapsed_ms < 2000 }) { 0 } else { 1 }
}
EOF
run_test "t2_tcp_echo32" "$work/t2_tcp_echo32.glorious"

# -----------------------------------------------------------------------------
# Test 3: AsyncIo Low-Level API + Epoll/EventFd/TimerFd Wrappers + Multi-Reactor Pool
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t3_asyncio_and_pool.glorious"
use std::reactor::{
    Epoll, EventFd, TimerFd, EPOLLIN, set_nonblocking,
    Reactor, AsyncSleep, AsyncIo, sleep_ms, spawn_fiber, run_reactor, run_reactor_pool,
    SendAsyncTask, send_async_task,
    tcp_listen, tcp_local_addr, tcp_accept, tcp_connect, tcp_read, tcp_write_all, tcp_close,
    monotonic_now_ns
};
use std::time::{Sleep, Clock};
use std::net::{Net, SocketAddr, IpAddr, Ipv4Addr};
use std::vec::{Vec};

fn spawn_raw_echo_client(port: u16) / {Reactor} {
    spawn_fiber(fn() / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), port);
        let fd = match(tcp_connect(addr)) { Ok(f) => f, Err(_) => abort("tcp_connect") };
        let payload = String::from("zero-color-asyncio").into_bytes();
        match(tcp_write_all(fd, payload)) { Ok(_) => (), Err(_) => abort("tcp_write_all") };
        let got = match(tcp_read(fd, 64usize)) { Ok(b) => b, Err(_) => abort("tcp_read") };
        let text = match(String::from_utf8(got)) { Ok(s) => s, Err(_) => abort("utf8") };
        if(text.as_str() != "zero-color-asyncio") { abort("mismatch") } else { () };
        discard(tcp_close(fd))
    })
}

fn make_pool_sleeper(id: i64) -> SendAsyncTask<i64> {
    send_async_task(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        sleep_ms(60u64);
        id * id
    })
}

fn main() -> i64 {
    // 1. Direct Epoll + EventFd + TimerFd wrapper verification.
    let ep = match(Epoll::new()) { Ok(e) => e, Err(_) => abort("ep") };
    let efd = match(EventFd::new(0u32, true)) { Ok(e) => e, Err(_) => abort("efd") };
    let tfd = match(TimerFd::new()) { Ok(t) => t, Err(_) => abort("tfd") };
    discard(set_nonblocking(EventFd::as_raw_fd(&efd), true));
    match(Epoll::add(&ep, EventFd::as_raw_fd(&efd), EPOLLIN, 777u64)) { Ok(_) => (), Err(_) => abort("add efd") };
    match(EventFd::notify(&efd, 5u64)) { Ok(_) => (), Err(_) => abort("notify") };
    let evs = match(Epoll::wait(&ep, 4usize, 500i32)) { Ok(v) => v, Err(_) => abort("wait") };
    if(Vec::len(&evs) != 1 or { (*Vec::index(&evs, 0)).token != 777u64 }) { abort("eventfd token") } else { () };
    let drained = match(EventFd::drain(&efd)) { Ok(n) => n, Err(_) => abort("drain") };
    if(drained != 5u64) { abort("eventfd count") } else { () };
    discard(TimerFd::arm_abs_ns(&tfd, monotonic_now_ns() + 5000000));
    discard(TimerFd::disarm(&tfd));

    // 2. Direct AsyncIo TCP echo round-trip on reactor.
    let echoed_len = run_reactor(fn() -> usize / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let bind_addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0u16);
        let lfd = match(tcp_listen(bind_addr, 32i32)) { Ok(f) => f, Err(_) => abort("listen") };
        let port = match(tcp_local_addr(lfd)) { Ok(a) => SocketAddr::port(a), Err(_) => abort("local_addr") };
        spawn_raw_echo_client(port);
        let (cfd, _) = match(tcp_accept(lfd)) { Ok(p) => p, Err(_) => abort("accept") };
        let req = match(tcp_read(cfd, 64usize)) { Ok(b) => b, Err(_) => abort("srv read") };
        let n = Vec::len(&req);
        match(tcp_write_all(cfd, req)) { Ok(_) => (), Err(_) => abort("srv write") };
        discard(tcp_close(cfd));
        discard(tcp_close(lfd));
        n
    });

    // 3. Multi-threaded reactor pool (2 OS reactor threads x 6 concurrent fibers each).
    let t0 = monotonic_now_ns();
    let mut tasks = Vec::new();
    let mut i = 0;
    while({ i < 12 }) {
        Vec::push(&mut tasks, make_pool_sleeper(i));
        i = i + 1
    };
    let res = run_reactor_pool(2usize, tasks);
    let pool_ms = (monotonic_now_ns() - t0) / 1000000;
    let mut sum = 0;
    let mut j = 0usize;
    while({ j < Vec::len(&res) }) { sum = sum + *Vec::index(&res, j); j = j + 1usize };

    println(String::from("asyncio_len=") + (echoed_len as i64).to_string().as_str() + " reactor_pool_sum=" + sum.to_string().as_str() + " ms=" + pool_ms.to_string().as_str());
    if(echoed_len == 18 and { sum == 506 } and { pool_ms < 300 }) { 0 } else { 1 }
}
EOF
run_test "t3_asyncio_and_pool" "$work/t3_asyncio_and_pool.glorious"

# -----------------------------------------------------------------------------
# Test 4a: Multi-Threaded Work-Stealing run_pool(4) + Linear Task<T> + cancel_task
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t4a_work_stealing_pool.glorious"
use std::task::{Task, TaskError, CancelOutcome, Spawn, TaskControl, spawn, join, cancel_task, run_inline, run_pool};
use std::reactor::{monotonic_now_ns};

fn cpu_work(seed: i64) -> i64 {
    let mut acc = seed;
    let mut i = 0;
    while({ i < 6000000 }) {
        acc = (acc * 1103515245 + 12345) % 2147483647;
        i = i + 1
    };
    acc
}

fn spawn_and_join_16(i: i64, n: i64) -> i64 / {Spawn<i64>, TaskControl<i64>} {
    if(i >= n) { 0 } else {
        let seed = i + 1;
        let h = spawn(fn() -> i64 { cpu_work(seed) });
        let rest = spawn_and_join_16(i + 1, n);
        let v = match(join(h)) { Ok(x) => x, Err(_) => abort("join failed") };
        (rest + v) % 2147483647
    }
}

fn cpu_batch() -> i64 / {Spawn<i64>, TaskControl<i64>} {
    spawn_and_join_16(0, 16)
}

fn main() -> i64 {
    let t0 = monotonic_now_ns();
    let serial_sum = run_inline(cpu_batch);
    let serial_ms = (monotonic_now_ns() - t0) / 1000000;

    let t1 = monotonic_now_ns();
    let parallel_sum = run_pool(4usize, cpu_batch);
    let parallel_ms = (monotonic_now_ns() - t1) / 1000000;

    // Test cancel_task: cancel queued tasks on a saturated 1-worker pool.
    let cancelled = run_pool(1usize, fn() -> i64 / {Spawn<i64>, TaskControl<i64>} {
        let blocker = spawn(fn() -> i64 { cpu_work(77) });
        let q1 = spawn(fn() -> i64 { cpu_work(88) });
        let q2 = spawn(fn() -> i64 { cpu_work(99) });
        let c1 = match(cancel_task(q1)) { CancelOutcome::Cancelled => 1, CancelOutcome::Completed(_) => 0 };
        let c2 = match(cancel_task(q2)) { CancelOutcome::Cancelled => 1, CancelOutcome::Completed(_) => 0 };
        let _ = match(join(blocker)) { Ok(v) => v, Err(_) => 0 };
        c1 + c2
    });

    println(String::from("serial_sum=") + serial_sum.to_string().as_str() + " serial_ms=" + serial_ms.to_string().as_str());
    println(String::from("parallel_sum=") + parallel_sum.to_string().as_str() + " parallel_ms=" + parallel_ms.to_string().as_str());
    println(String::from("cancelled=") + cancelled.to_string().as_str());
    if(serial_sum == parallel_sum and { parallel_ms < serial_ms } and { cancelled >= 1 }) { 0 } else { 1 }
}
EOF
run_test "t4a_work_stealing_pool" "$work/t4a_work_stealing_pool.glorious"

# -----------------------------------------------------------------------------
# Test 4b: Owned Heap Values (String) Across Multi-Threaded run_async Pool
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t4b_string_pool.glorious"
use std::task::{Spawn, TaskControl, SendWork, send_work, spawn_work, spawn, join, run_async};

fn make_str_task(id: i64) -> SendWork<String> {
    send_work(fn() -> String { String::from("owned-worker-payload-string-") + id.to_string().as_str() })
}

fn main() -> i64 {
    let ok = run_async(fn() -> Bool / {Spawn<String>, TaskControl<String>} {
        let a = spawn_work(make_str_task(1));
        let b = spawn_work(make_str_task(2));
        let c = spawn(fn() -> String { String::from("owned-worker-payload-string-3") });
        let d = spawn_work(make_str_task(4));
        let sa = match(join(a)) { Ok(s) => s, Err(_) => String::new() };
        let sb = match(join(b)) { Ok(s) => s, Err(_) => String::new() };
        let sc = match(join(c)) { Ok(s) => s, Err(_) => String::new() };
        let sd = match(join(d)) { Ok(s) => s, Err(_) => String::new() };
        sa.as_str() == "owned-worker-payload-string-1"
            and { sb.as_str() == "owned-worker-payload-string-2" }
            and { sc.as_str() == "owned-worker-payload-string-3" }
            and { sd.as_str() == "owned-worker-payload-string-4" }
    });
    println(String::from("string_pool=") + (if(ok) { "ok" } else { "fail" }));
    if(ok) { 0 } else { 1 }
}
EOF
run_test "t4b_string_pool" "$work/t4b_string_pool.glorious"

# -----------------------------------------------------------------------------
# Test 5: Zero-Color Polymorphism Proof (Exact Same User Functions!)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t5_zero_color_poly.glorious"
use std::task::{Task, Spawn, TaskControl, spawn, join, run_inline, run_pool};
use std::reactor::{Reactor, AsyncSleep, AsyncIo, spawn_fiber, run_reactor, run_async_tasks, monotonic_now_ns};
use std::net::{Net, TcpListener, TcpStream, SocketAddr, IpAddr, Ipv4Addr, Shutdown, run_net};
use std::time::{Sleep, Clock, Duration, sleep};
use std::host::{run_host};
use std::thread::{spawn_os, join_os, AtomicInt, fetch_add, load, share};
use std::vec::{Vec};

// 1) Zero-color Spawn/TaskControl function (NO async/await!)
fn compute_squares_rec(i: i64, n: i64) -> i64 / {Spawn<i64>, TaskControl<i64>} {
    if(i > n) { 0 } else {
        let x = i;
        let h = spawn(fn() -> i64 { x * x });
        let rest = compute_squares_rec(i + 1, n);
        let v = match(join(h)) { Ok(x) => x, Err(_) => 0 };
        rest + v
    }
}
fn compute_squares() -> i64 / {Spawn<i64>, TaskControl<i64>} {
    compute_squares_rec(1, 10)
}

// 2) Zero-color Net client function (NO async/await!)
fn ping_server(port: u16, tag: &str) -> String / {Net} {
    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), port);
    let mut s = match(TcpStream::connect_addr(addr)) { Ok(c) => c, Err(_) => abort("connect") };
    let data = String::from(tag).into_bytes();
    let n = Vec::len(&data);
    match(TcpStream::write_all(&mut s, &data)) { Ok(_) => (), Err(_) => abort("write") };
    let echoed = match(TcpStream::read_exact(&mut s, n)) { Ok(b) => b, Err(_) => abort("read") };
    discard(TcpStream::shutdown(&s, Shutdown::Both));
    match(String::from_utf8(echoed)) { Ok(t) => t, Err(_) => String::new() }
}

// 3) Zero-color Sleep+Clock function (NO async/await!)
fn timed_sleep_40() -> i64 / {Sleep, Clock} {
    let t0 = monotonic();
    sleep(Duration::from_millis(40u64));
    let elapsed_ms = (monotonic() - t0) / 1000000;
    if(elapsed_ms >= 30) { 1 } else { 0 }
}

fn spawn_poly_client(port: u16, ok: AtomicInt) / {Reactor} {
    spawn_fiber(fn() / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        // Calls the EXACT SAME `ping_server` inside the async epoll reactor!
        let r = ping_server(port, "zero-color-net");
        if(r.as_str() == "zero-color-net") { discard(fetch_add(&ok, 1)) } else { () }
    })
}

fn spawn_echo_once(stream: TcpStream) / {Reactor} {
    spawn_fiber(fn() / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let mut s = stream;
        match(TcpStream::read(&mut s, 256usize)) {
            Ok(b) => discard(TcpStream::write_all(&mut s, &b)),
            Err(_) => ()
        };
        discard(TcpStream::shutdown(&s, Shutdown::Both))
    })
}

fn main() -> i64 {
    // Proof 1: Same `compute_squares` under run_inline AND run_pool(4)!
    let r_inline = run_inline(compute_squares);
    let r_pool = run_pool(4usize, compute_squares);

    // Proof 2: Same `ping_server` synchronously under `run_net` AND concurrently under `run_reactor`!
    let sync_net_ok = run_net(fn() -> Bool / {Net} {
        let listener = match(TcpListener::bind("127.0.0.1:0")) { Ok(l) => l, Err(_) => abort("bind") };
        let port = match(TcpListener::local_addr(&listener)) { Ok(a) => SocketAddr::port(a), Err(_) => abort("addr") };
        let cli = spawn_os(fn() -> String / {Console} {
            let p = port;
            run_net(fn() -> String / {Net} { ping_server(p, "zero-color-net") })
        });
        let (mut srv, _) = match(TcpListener::accept(&listener)) { Ok(p) => p, Err(_) => abort("accept") };
        match(TcpStream::read(&mut srv, 256usize)) {
            Ok(b) => discard(TcpStream::write_all(&mut srv, &b)),
            Err(_) => ()
        };
        discard(TcpStream::shutdown(&srv, Shutdown::Both));
        let got = join_os(cli);
        got.as_str() == "zero-color-net"
    });

    let async_net_ok = AtomicInt::new(0);
    let aok = share(&async_net_ok);
    run_reactor(fn() / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        let listener = match(TcpListener::bind("127.0.0.1:0")) { Ok(l) => l, Err(_) => abort("bind2") };
        let port = match(TcpListener::local_addr(&listener)) { Ok(a) => SocketAddr::port(a), Err(_) => abort("addr2") };
        let mut i = 0;
        while({ i < 8 }) {
            spawn_poly_client(port, share(&aok));
            i = i + 1
        };
        let mut acc = 0;
        while({ acc < 8 }) {
            let (s, _) = match(TcpListener::accept(&listener)) { Ok(p) => p, Err(_) => abort("acc2") };
            spawn_echo_once(s);
            acc = acc + 1
        }
    });

    // Proof 3: Same `timed_sleep_40` synchronously under `run_host` AND concurrently (8x) under `run_reactor`!
    let sync_sleep_ok = run_host(fn() -> i64 / {std::host::FileRead, std::host::FileWrite, std::host::FileList, std::host::FileChange, std::host::Process, std::host::Diagnostic, std::host::ProcessEnvironment, std::host::ProcessArgs, Clock, std::host::Entropy, std::host::FileMetadata, std::host::FileAppend, std::host::FileRename, std::host::ProcessEnvironmentList, std::host::ProcessEnvironmentChange, Sleep, Net, std::host::FileHandle, std::host::ChildProcess} {
        timed_sleep_40()
    });
    let t0 = monotonic_now_ns();
    let mut sleep_tasks = Vec::new();
    let mut k = 0;
    while({ k < 8 }) {
        Vec::push(&mut sleep_tasks, fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} { timed_sleep_40() });
        k = k + 1
    };
    let sleep_res = run_async_tasks(sleep_tasks);
    let sleep_ms_total = (monotonic_now_ns() - t0) / 1000000;
    let mut async_sleep_ok = 0;
    let mut m = 0usize;
    while({ m < Vec::len(&sleep_res) }) { async_sleep_ok = async_sleep_ok + *Vec::index(&sleep_res, m); m = m + 1usize };

    println(String::from("poly_tasks: inline=") + r_inline.to_string().as_str() + " pool=" + r_pool.to_string().as_str());
    println(String::from("poly_net: sync=") + (if(sync_net_ok) { "ok" } else { "fail" }) + " async=" + load(&async_net_ok).to_string().as_str() + "/8");
    println(String::from("poly_sleep: sync=") + sync_sleep_ok.to_string().as_str() + " async=" + async_sleep_ok.to_string().as_str() + "/8 ms=" + sleep_ms_total.to_string().as_str());

    if(r_inline == 385 and { r_pool == 385 } and { sync_net_ok } and { load(&async_net_ok) == 8 }
       and { sync_sleep_ok == 1 } and { async_sleep_ok == 8 } and { sleep_ms_total < 200 }) { 0 } else { 1 }
}
EOF
run_test "t5_zero_color_poly" "$work/t5_zero_color_poly.glorious"

# -----------------------------------------------------------------------------
# Test 6: Backwards-Compatibility (run_inline + round_robin + linear Task enforcement)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t6_backcompat.glorious"
use std::task::{Task, TaskError, CancelOutcome, Spawn, TaskControl, spawn, join, cancel_task, run_inline, yield_now, round_robin};
use std::generator::{Yield, Coroutine, generator};
use std::vec::{Vec};

fn worker(steps: i64, mult: i64) -> Coroutine<(), (), i64> {
    generator({ step_loop(steps, mult, 0) })
}
fn step_loop(steps: i64, mult: i64, i: i64) -> i64 / {Yield<(), ()>} {
    if(i >= steps) { steps * mult } else { yield_now(); step_loop(steps, mult, i + 1) }
}

fn main() -> i64 {
    let n = run_inline({
        let a = spawn({ 6 * 7 });
        let b = spawn({ 5 });
        let first = match(join(a)) { Ok(x) => x, Err(_) => 0 };
        let second = match(cancel_task(b)) { CancelOutcome::Completed(x) => x, CancelOutcome::Cancelled => 0 };
        first * 10 + second
    });
    let rr = round_robin([worker(2, 10), worker(1, 20), worker(3, 30)]);
    let sum = *Vec::index(&rr, 0) + *Vec::index(&rr, 1) + *Vec::index(&rr, 2);
    println(String::from("backcompat: inline=") + n.to_string().as_str() + " rr_sum=" + sum.to_string().as_str());
    if(n == 425 and { sum == 130 }) { 0 } else { 1 }
}
EOF
run_test "t6_backcompat" "$work/t6_backcompat.glorious"

# -----------------------------------------------------------------------------
# Test 7: Static Linearity Check (Unconsumed Task<T> MUST fail to compile!)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t7_linear_task_fail.glorious"
use std::task::{Spawn, TaskControl, spawn, join, run_pool};

fn main() -> i64 {
    run_pool(2usize, fn() -> i64 / {Spawn<i64>, TaskControl<i64>} {
        let a = spawn({ 10 });
        let b = spawn({ 20 });
        let _ = join(a);
        // `b` is intentionally leaked — compiler MUST reject!
        0
    })
}
EOF
run_compile_fail_test "t7_linear_task_fail" "$work/t7_linear_task_fail.glorious" "Task"

# -----------------------------------------------------------------------------
# Test 8: Fallible ReactorDriver + Error Handling (no aborts on syscall error)
# -----------------------------------------------------------------------------
cat << 'EOF' > "$work/t8_reactor_error_handling.glorious"
use std::reactor::{
    ReactorDriver, Epoll, EventFd, EPOLLIN, EPOLLERR, EBADF,
    Reactor, AsyncSleep, AsyncIo, wait_fd, sleep_ms,
    try_run_reactor, try_run_async_tasks, try_run_reactor_pool, send_async_task
};
use std::time::{Sleep, Clock};
use std::net::{Net};
use std::vec::{Vec};

fn main() -> i64 {
    // 1. Fallible creation of ReactorDriver succeeds.
    let mut driver = match(ReactorDriver::try_new()) {
        Ok(d) => d,
        Err(_) => return(1, @main)
    };

    // 2. Registering an invalid FD (-1 and closed/unopened 999999) returns Err(EBADF) instead of aborting.
    let bad_reg_neg = match(ReactorDriver::try_register_fd(&mut driver, 0i32 - 1i32, EPOLLIN)) {
        Ok(_) => false,
        Err(e) => e.code == EBADF
    };
    let bad_reg_closed = match(ReactorDriver::try_register_fd(&mut driver, 999999i32, EPOLLIN)) {
        Ok(_) => false,
        Err(e) => e.code == EBADF
    };
    let bad_reg_ok = bad_reg_neg and { bad_reg_closed };

    // 3. Unregistering an invalid FD (-1) returns Err(EBADF) instead of aborting.
    let bad_unreg_ok = match(ReactorDriver::try_unregister_fd(&mut driver, 0i32 - 1i32)) {
        Ok(_) => false,
        Err(e) => e.code == EBADF
    };

    // 4. Registering and unregistering a valid EventFd works and propagates wakeups.
    let efd = match(EventFd::new(0u32, true)) { Ok(e) => e, Err(_) => return(2, @main) };
    let fd = EventFd::as_raw_fd(&efd);
    let reg_ok = match(ReactorDriver::try_register_fd(&mut driver, fd, EPOLLIN)) {
        Ok(_) => true,
        Err(_) => false
    };
    let wake_ok = match(EventFd::notify(&efd, 1u64)) { Ok(_) => true, Err(_) => false };
    let poll_ok = match(ReactorDriver::try_poll(&driver, 8usize, 100i32)) {
        Ok(evs) => Vec::len(&evs) >= 1usize,
        Err(_) => false
    };
    discard(EventFd::drain(&efd));
    let unreg_ok = match(ReactorDriver::try_unregister_fd(&mut driver, fd)) {
        Ok(_) => true,
        Err(_) => false
    };

    // 5. Waiting on an invalid FD inside `try_run_reactor` wakes with EPOLLERR instead of aborting.
    let bad_wait_revents = match(try_run_reactor(fn() -> u32 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        wait_fd(0i32 - 1i32, EPOLLIN)
    })) {
        Ok(rev) => rev,
        Err(_) => 0u32
    };

    // 6. `try_run_reactor`, `try_run_async_tasks`, `try_run_reactor_pool` return Ok on valid work.
    let r_ok = match(try_run_reactor(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} {
        sleep_ms(5u64);
        42
    })) {
        Ok(v) => v == 42,
        Err(_) => false
    };

    let mut tasks = Vec::new();
    Vec::push(&mut tasks, fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} { sleep_ms(5u64); 10 });
    Vec::push(&mut tasks, fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} { sleep_ms(5u64); 20 });
    let batch_ok = match(try_run_async_tasks(tasks)) {
        Ok(vs) => Vec::len(&vs) == 2usize and { *Vec::index(&vs, 0usize) == 10 } and { *Vec::index(&vs, 1usize) == 20 },
        Err(_) => false
    };

    let mut ptasks = Vec::new();
    Vec::push(&mut ptasks, send_async_task(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} { sleep_ms(5u64); 3 }));
    Vec::push(&mut ptasks, send_async_task(fn() -> i64 / {Reactor, AsyncSleep, Sleep, Clock, Net, AsyncIo, Console} { sleep_ms(5u64); 4 }));
    let pool_ok = match(try_run_reactor_pool(2usize, ptasks)) {
        Ok(vs) => Vec::len(&vs) == 2usize and { *Vec::index(&vs, 0usize) + *Vec::index(&vs, 1usize) == 7 },
        Err(_) => false
    };

    println(String::from("reactor_err: bad_reg=") + (if(bad_reg_ok) { "ok" } else { "fail" })
        + " bad_unreg=" + (if(bad_unreg_ok) { "ok" } else { "fail" })
        + " reg_poll=" + (if(reg_ok and { wake_ok } and { poll_ok } and { unreg_ok }) { "ok" } else { "fail" })
        + " bad_wait_err=" + (if(bad_wait_revents == EPOLLERR) { "ok" } else { "fail" })
        + " try_apis=" + (if(r_ok and { batch_ok } and { pool_ok }) { "ok" } else { "fail" }));

    if(bad_reg_ok and { bad_unreg_ok } and { reg_ok } and { wake_ok } and { poll_ok } and { unreg_ok }
       and { bad_wait_revents == EPOLLERR } and { r_ok } and { batch_ok } and { pool_ok }) { 0 } else { 1 }
}
EOF
run_test "t8_reactor_error_handling" "$work/t8_reactor_error_handling.glorious"

echo ""
echo "ASYNC SUITE: $passed/$total passed ($failed failed)"
[ "$failed" -eq 0 ]
