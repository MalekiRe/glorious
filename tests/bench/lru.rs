// A least-recently-used cache in front of a slow store: a hash map from key
// to a node of a doubly linked list kept in recency order, the nodes in a
// `Vec` linked by index. A skewed stream of requests; hits, misses and a
// checksum of what was read.
use std::collections::HashMap;

struct Node { key: i64, value: i64, prev: usize, next: usize }

// Node 0 is the list's sentinel: its `next` is the most recently used.
struct Lru { map: HashMap<i64, usize>, nodes: Vec<Node>, capacity: usize, free: Vec<usize> }

impl Lru {
    fn new(capacity: usize) -> Lru {
        let mut nodes = Vec::with_capacity(capacity + 1);
        nodes.push(Node { key: 0, value: 0, prev: 0, next: 0 });
        Lru { map: HashMap::new(), nodes, capacity, free: Vec::new() }
    }

    fn unlink(&mut self, i: usize) {
        let (p, n) = (self.nodes[i].prev, self.nodes[i].next);
        self.nodes[p].next = n;
        self.nodes[n].prev = p;
    }

    fn push_front(&mut self, i: usize) {
        let first = self.nodes[0].next;
        self.nodes[i].prev = 0;
        self.nodes[i].next = first;
        self.nodes[first].prev = i;
        self.nodes[0].next = i;
    }

    fn get(&mut self, key: i64) -> Option<i64> {
        let i = *self.map.get(&key)?;
        self.unlink(i);
        self.push_front(i);
        Some(self.nodes[i].value)
    }

    fn put(&mut self, key: i64, value: i64) {
        if let Some(&i) = self.map.get(&key) {
            self.nodes[i].value = value;
            self.unlink(i);
            self.push_front(i);
            return;
        }
        if self.map.len() >= self.capacity {
            let last = self.nodes[0].prev;
            self.unlink(last);
            self.map.remove(&self.nodes[last].key);
            self.free.push(last);
        }
        let node = Node { key, value, prev: 0, next: 0 };
        let i = match self.free.pop() {
            Some(i) => { self.nodes[i] = node; i }
            None => { self.nodes.push(node); self.nodes.len() - 1 }
        };
        self.map.insert(key, i);
        self.push_front(i);
    }
}

// What the slow store holds for a key.
fn load(key: i64) -> i64 { (key * 2654435761) & 1048575 }

fn main() {
    let mut cache = Lru::new(40000);
    let mut seed: i64 = 7;
    let (mut hits, mut misses) = (0, 0);
    let mut checksum: i64 = 0;
    for _ in 0..3000000 {
        seed = (seed * 1103515245 + 12345) & 2147483647;
        // Most requests are for a small set of keys, some for any.
        let key = if seed % 10 < 8 { seed / 10 % 50000 } else { seed / 10 % 1000000 };
        let value = match cache.get(key) {
            Some(v) => { hits += 1; v }
            None => { misses += 1; let v = load(key); cache.put(key, v); v }
        };
        checksum = (checksum * 31 + value) & 72057594037927935;
    }
    println!("{}", hits);
    println!("{}", misses);
    println!("{}", checksum);
}
