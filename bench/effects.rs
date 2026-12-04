// Effect handlers at work, in Rust's closest terms: a binary tree's keys
// walked with a visitor closure that sums them and as iterators compared
// pairwise (same fringe); and a counter kept behind get/put closures in a
// loop.
use std::cell::Cell;

struct Node { left: Tree, key: i64, right: Tree }
type Tree = Option<Box<Node>>;

fn insert(t: &mut Tree, key: i64) {
    let mut slot = t;
    while let Some(node) = slot {
        slot = if key < node.key { &mut node.left } else { &mut node.right };
    }
    *slot = Some(Box::new(Node { left: None, key, right: None }));
}

// The keys in order, each given to `visit`.
fn walk(t: &Tree, visit: &mut impl FnMut(i64)) {
    if let Some(node) = t {
        walk(&node.left, visit);
        visit(node.key);
        walk(&node.right, visit);
    }
}

// The keys in order, as an iterator.
struct InOrder<'a> { stack: Vec<&'a Node> }
impl<'a> InOrder<'a> {
    fn new(t: &'a Tree) -> Self { let mut it = InOrder { stack: Vec::new() }; it.descend(t); it }
    fn descend(&mut self, mut t: &'a Tree) {
        while let Some(node) = t { self.stack.push(node); t = &node.left; }
    }
}
impl<'a> Iterator for InOrder<'a> {
    type Item = i64;
    fn next(&mut self) -> Option<i64> {
        let node = self.stack.pop()?;
        self.descend(&node.right);
        Some(node.key)
    }
}

// The keys inserted from `from` on, `step` apart, round and round.
fn build(keys: &[i64], from: usize, step: usize) -> Tree {
    let mut t = None;
    let n = keys.len();
    for i in 0..n { insert(&mut t, keys[(from + i * step) % n]); }
    t
}

// How many keys the two trees have the same, place by place.
fn same_fringe(a: &Tree, b: &Tree) -> i64 {
    InOrder::new(a).zip(InOrder::new(b)).filter(|(x, y)| x == y).count() as i64
}

// Collatz steps of every number below `limit`, the running count kept in
// the state.
fn collatz_steps(limit: i64, get: &dyn Fn() -> i64, put: &dyn Fn(i64)) -> i64 {
    for n in 1..limit {
        let mut x = n;
        while x != 1 {
            x = if x % 2 == 0 { x / 2 } else { 3 * x + 1 };
            put(get() + 1);
        }
    }
    get()
}

fn main() {
    let mut seed: i64 = 5;
    let keys: Vec<i64> = (0..100000).map(|_| { seed = (seed * 1103515245 + 12345) & 2147483647; seed / 16 % 1000000 }).collect();
    // 100000 and 7 have no factor in common: every key is inserted once.
    let a = build(&keys, 0, 1);
    let b = build(&keys, 3, 7);

    let mut total = 0;
    for _ in 0..10 {
        walk(&a, &mut |v| total += v);
    }
    println!("{}", total);
    println!("{}", same_fringe(&a, &b));

    let count = Cell::new(0);
    let steps = collatz_steps(100000, &|| count.get(), &|v| count.set(v));
    println!("{}", steps);
}
