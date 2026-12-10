// Tasks that take turns, talking through bounded channels: `async` functions
// run by a small single-threaded executor, woken through `Waker`s. Three
// programs run on it: the concurrent prime sieve (a chain of filter tasks
// that grows by one for each prime found), a token passed round a ring of
// 503 tasks, and a pool of workers fed jobs by a producer, their results
// gathered by a collector.
use std::cell::RefCell;
use std::collections::VecDeque;
use std::future::Future;
use std::pin::Pin;
use std::rc::Rc;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Wake, Waker};

type Task = Pin<Box<dyn Future<Output = i64>>>;

// A bounded queue, and the tasks waiting to receive from it (when it is
// empty) or to send to it (when it is full).
struct Channel {
    items: VecDeque<i64>,
    capacity: usize,
    receivers: VecDeque<Waker>,
    senders: VecDeque<Waker>,
}

#[derive(Clone)]
struct Chan(Rc<RefCell<Channel>>);

impl Chan {
    fn open(capacity: usize) -> Chan {
        Chan(Rc::new(RefCell::new(Channel {
            items: VecDeque::new(),
            capacity,
            receivers: VecDeque::new(),
            senders: VecDeque::new(),
        })))
    }
    fn send(&self, v: i64) -> SendFuture<'_> {
        SendFuture { ch: self, v }
    }
    fn recv(&self) -> RecvFuture<'_> {
        RecvFuture { ch: self }
    }
}

struct SendFuture<'a> {
    ch: &'a Chan,
    v: i64,
}

impl Future for SendFuture<'_> {
    type Output = ();
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        let mut ch = self.ch.0.borrow_mut();
        if ch.items.len() < ch.capacity {
            ch.items.push_back(self.v);
            if let Some(r) = ch.receivers.pop_front() {
                r.wake();
            }
            Poll::Ready(())
        } else {
            ch.senders.push_back(cx.waker().clone());
            Poll::Pending
        }
    }
}

struct RecvFuture<'a> {
    ch: &'a Chan,
}

impl Future for RecvFuture<'_> {
    type Output = i64;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<i64> {
        let mut ch = self.ch.0.borrow_mut();
        match ch.items.pop_front() {
            Some(v) => {
                if let Some(w) = ch.senders.pop_front() {
                    w.wake();
                }
                Poll::Ready(v)
            }
            None => {
                ch.receivers.push_back(cx.waker().clone());
                Poll::Pending
            }
        }
    }
}

// Tasks started by tasks, waiting for the executor to take them.
#[derive(Clone)]
struct Spawner(Rc<RefCell<Vec<Task>>>);

impl Spawner {
    fn spawn(&self, task: impl Future<Output = i64> + 'static) {
        self.0.borrow_mut().push(Box::pin(task));
    }
}

struct TaskWaker {
    id: usize,
    ready: Arc<Mutex<VecDeque<usize>>>,
}

impl Wake for TaskWaker {
    fn wake(self: Arc<Self>) {
        self.ready.lock().unwrap().push_back(self.id);
    }
}

// The tasks run until none can go on; the sum of what those that ended
// made.
fn run<F: Future<Output = i64> + 'static>(first: impl FnOnce(Spawner) -> F) -> i64 {
    let spawner = Spawner(Rc::new(RefCell::new(Vec::new())));
    let ready = Arc::new(Mutex::new(VecDeque::new()));
    let mut tasks: Vec<Option<(Task, Waker)>> = Vec::new();
    let mut finished = 0;
    spawner.spawn(first(spawner.clone()));
    loop {
        for task in spawner.0.borrow_mut().drain(..) {
            let id = tasks.len();
            let waker = Waker::from(Arc::new(TaskWaker { id, ready: ready.clone() }));
            tasks.push(Some((task, waker)));
            ready.lock().unwrap().push_back(id);
        }
        let next = ready.lock().unwrap().pop_front();
        let Some(id) = next else { break };
        if let Some((task, waker)) = &mut tasks[id] {
            let mut cx = Context::from_waker(waker);
            if let Poll::Ready(result) = task.as_mut().poll(&mut cx) {
                finished += result;
                tasks[id] = None;
            }
        }
    }
    finished
}

// ---- The prime sieve.

async fn counter(out: Chan, from: i64) -> i64 {
    let mut n = from;
    loop {
        out.send(n).await;
        n += 1;
    }
}

async fn filter(input: Chan, output: Chan, p: i64) -> i64 {
    loop {
        let v = input.recv().await;
        if v % p != 0 {
            output.send(v).await;
        }
    }
}

// The first `count` primes: the sum of them, and the last.
async fn sieve(sp: Spawner, count: i64) -> i64 {
    let mut ch = Chan::open(8);
    sp.spawn(counter(ch.clone(), 2));
    let mut sum = 0;
    let mut last = 0;
    for _ in 0..count {
        let p = ch.recv().await;
        sum += p;
        last = p;
        let next = Chan::open(8);
        sp.spawn(filter(ch, next.clone(), p));
        ch = next;
    }
    sum * 100000 + last
}

// ---- The ring: each takes the token, and passes it on less one; whoever
// is given 0 ends, with its number.

async fn link(id: i64, input: Chan, output: Chan) -> i64 {
    loop {
        let token = input.recv().await;
        if token == 0 {
            return id;
        }
        output.send(token - 1).await;
    }
}

async fn ring(sp: Spawner, size: i64, token: i64) -> i64 {
    let first = Chan::open(1);
    let mut input = first.clone();
    for id in 1..=size {
        let output = if id == size { first.clone() } else { Chan::open(1) };
        sp.spawn(link(id, input, output.clone()));
        input = output;
    }
    first.send(token).await;
    0
}

// ---- The pool: a job is a number; its result the steps it takes to reach
// 1 by Collatz's rule. -1 tells a worker to stop.

fn collatz(n: i64) -> i64 {
    let mut x = n;
    let mut steps = 0;
    while x != 1 {
        x = if x % 2 == 0 { x / 2 } else { 3 * x + 1 };
        steps += 1;
    }
    steps
}

async fn producer(jobs: Chan, count: i64, workers: i64) -> i64 {
    for j in 1..=count {
        jobs.send(j).await;
    }
    for _ in 0..workers {
        jobs.send(-1).await;
    }
    0
}

async fn worker(jobs: Chan, results: Chan) -> i64 {
    loop {
        let j = jobs.recv().await;
        if j < 0 {
            results.send(-1).await;
            return 0;
        }
        results.send(collatz(j)).await;
    }
}

async fn pool(sp: Spawner, count: i64, workers: i64) -> i64 {
    let jobs = Chan::open(64);
    let results = Chan::open(64);
    sp.spawn(producer(jobs.clone(), count, workers));
    for _ in 0..workers {
        sp.spawn(worker(jobs.clone(), results.clone()));
    }
    let mut stopped = 0;
    let mut total = 0;
    let mut most = 0;
    while stopped < workers {
        let r = results.recv().await;
        if r < 0 {
            stopped += 1;
        } else {
            total += r;
            most = most.max(r);
        }
    }
    total * 1000 + most
}

fn main() {
    println!("{}", run(|sp| sieve(sp, 2000)));
    println!("{}", run(|sp| ring(sp, 503, 2000000)));
    println!("{}", run(|sp| pool(sp, 300000, 8)));
}
