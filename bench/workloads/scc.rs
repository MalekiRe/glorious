// A dependency graph's analysis: a generated graph of a million nodes and
// about four million edges, in compressed sparse rows. Its strongly
// connected components are found by Tarjan's algorithm (without recursion),
// the components' graph is walked for the heaviest chain of dependencies,
// and the nodes are visited breadth first from node 0.
use std::collections::VecDeque;

struct Rng {
    state: i64,
}
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
}

// Edges by their source: those of `u` are `targets[starts[u]..starts[u + 1]]`.
struct Graph {
    starts: Vec<usize>,
    targets: Vec<usize>,
}

impl Graph {
    fn nodes(&self) -> usize {
        self.starts.len() - 1
    }

    fn from_edges(n: usize, from: &[usize], to: &[usize]) -> Graph {
        let mut starts = vec![0usize; n + 1];
        for &u in from {
            starts[u + 1] += 1;
        }
        for u in 0..n {
            starts[u + 1] += starts[u];
        }
        let mut fill = starts.clone();
        let mut targets = vec![0usize; to.len()];
        for (&u, &v) in from.iter().zip(to) {
            targets[fill[u]] = v;
            fill[u] += 1;
        }
        Graph { starts, targets }
    }
}

// Nodes in blocks of 100: inside a block, edges anywhere; between blocks,
// only to a later one, near or far.
fn generate(rng: &mut Rng, n: usize, degree: usize) -> Graph {
    let mut from = Vec::with_capacity(n * degree);
    let mut to = Vec::with_capacity(n * degree);
    for u in 0..n {
        let block = u / 100;
        for _ in 0..degree {
            let r = rng.next();
            let v = if r % 8 < 5 {
                block * 100 + (rng.next() as usize) % 100
            } else if r % 8 < 7 {
                u + 1 + (rng.next() as usize) % 300
            } else {
                u + (rng.next() as usize) % (n - u)
            };
            if v < n {
                from.push(u);
                to.push(v);
            }
        }
    }
    Graph::from_edges(n, &from, &to)
}

struct Frame {
    node: usize,
    edge: usize,
}

struct Components {
    of: Vec<usize>,
    sizes: Vec<usize>,
}

const NONE: usize = usize::MAX;

// Tarjan's algorithm. Components are numbered as they are completed: each
// one's edges lead only to components numbered before it.
fn components(g: &Graph) -> Components {
    let n = g.nodes();
    let mut index = vec![NONE; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut of = vec![NONE; n];
    let mut sizes = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    let mut calls: Vec<Frame> = Vec::new();
    let mut next_index = 0;
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        index[root] = next_index;
        low[root] = next_index;
        next_index += 1;
        stack.push(root);
        on_stack[root] = true;
        calls.push(Frame { node: root, edge: g.starts[root] });
        while let Some(top) = calls.last_mut() {
            let u = top.node;
            let e = top.edge;
            if e < g.starts[u + 1] {
                top.edge = e + 1;
                let v = g.targets[e];
                if index[v] == NONE {
                    index[v] = next_index;
                    low[v] = next_index;
                    next_index += 1;
                    stack.push(v);
                    on_stack[v] = true;
                    calls.push(Frame { node: v, edge: g.starts[v] });
                } else if on_stack[v] && index[v] < low[u] {
                    low[u] = index[v];
                }
            } else {
                calls.pop();
                if low[u] == index[u] {
                    let c = sizes.len();
                    let mut size = 0;
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        of[w] = c;
                        size += 1;
                        if w == u {
                            break;
                        }
                    }
                    sizes.push(size);
                }
                if let Some(parent) = calls.last() {
                    let p = parent.node;
                    if low[u] < low[p] {
                        low[p] = low[u];
                    }
                }
            }
        }
    }
    Components { of, sizes }
}

// The heaviest chain of components, each weighing its size.
fn heaviest_chain(g: &Graph, comps: &Components) -> usize {
    let c = comps.sizes.len();
    let mut from = Vec::new();
    let mut to = Vec::new();
    for u in 0..g.nodes() {
        for &v in &g.targets[g.starts[u]..g.starts[u + 1]] {
            let a = comps.of[u];
            let b = comps.of[v];
            if a != b {
                from.push(a);
                to.push(b);
            }
        }
    }
    let dag = Graph::from_edges(c, &from, &to);
    let mut weight = vec![0usize; c];
    let mut best = 0;
    for k in 0..c {
        let mut most = 0;
        for &d in &dag.targets[dag.starts[k]..dag.starts[k + 1]] {
            if weight[d] > most {
                most = weight[d];
            }
        }
        weight[k] = most + comps.sizes[k];
        if weight[k] > best {
            best = weight[k];
        }
    }
    best
}

// How many nodes are reached from `source`, the sum of their depths and the
// greatest depth.
fn breadth_first(g: &Graph, source: usize) -> (usize, usize, usize) {
    let mut depth = vec![NONE; g.nodes()];
    let mut queue = VecDeque::new();
    depth[source] = 0;
    queue.push_back(source);
    let (mut reached, mut total, mut deepest) = (0, 0, 0);
    while let Some(u) = queue.pop_front() {
        reached += 1;
        let d = depth[u];
        total += d;
        if d > deepest {
            deepest = d;
        }
        for &v in &g.targets[g.starts[u]..g.starts[u + 1]] {
            if depth[v] == NONE {
                depth[v] = d + 1;
                queue.push_back(v);
            }
        }
    }
    (reached, total, deepest)
}

fn main() {
    let mut rng = Rng { state: 2024 };
    let g = generate(&mut rng, 1000000, 4);
    println!("{}", g.targets.len());
    let comps = components(&g);
    let largest = comps.sizes.iter().copied().max().unwrap_or(0);
    let single = comps.sizes.iter().filter(|&&s| s == 1).count();
    println!("{}", comps.sizes.len());
    println!("{}", largest);
    println!("{}", single);
    println!("{}", heaviest_chain(&g, &comps));
    let (reached, total, deepest) = breadth_first(&g, 0);
    println!("{}", reached);
    println!("{}", total);
    println!("{}", deepest);
}
