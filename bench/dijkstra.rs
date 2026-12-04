// Shortest paths on a generated road network: Dijkstra's algorithm with a
// binary heap, from several sources; the sum of the distances found.
use std::cmp::Reverse;
use std::collections::BinaryHeap;

struct Edge { to: usize, weight: i64 }

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 { self.state = (self.state * 1103515245 + 12345) & 2147483647; self.state }
    fn below(&mut self, n: i64) -> i64 { self.next() / 7 % n }
}

fn make_graph(n: usize, degree: usize, rng: &mut Rng) -> Vec<Vec<Edge>> {
    let mut graph: Vec<Vec<Edge>> = (0..n).map(|_| Vec::new()).collect();
    for u in 0..n {
        // A road to the next town, so that every town can be reached, and
        // some to towns anywhere.
        let w = 1 + rng.below(100);
        graph[u].push(Edge { to: (u + 1) % n, weight: w });
        for _ in 1..degree {
            let v = rng.below(n as i64) as usize;
            let w = 1 + rng.below(1000);
            graph[u].push(Edge { to: v, weight: w });
        }
    }
    graph
}

fn shortest(graph: &[Vec<Edge>], source: usize) -> Vec<i64> {
    let mut dist = vec![i64::MAX; graph.len()];
    let mut heap = BinaryHeap::new();
    dist[source] = 0;
    heap.push(Reverse((0, source)));
    while let Some(Reverse((du, u))) = heap.pop() {
        if du > dist[u] { continue; }
        for e in &graph[u] {
            let nd = du + e.weight;
            if nd < dist[e.to] {
                dist[e.to] = nd;
                heap.push(Reverse((nd, e.to)));
            }
        }
    }
    dist
}

fn main() {
    let n = 200000;
    let mut rng = Rng { state: 42 };
    let graph = make_graph(n, 6, &mut rng);
    let mut total: i64 = 0;
    let mut farthest = 0;
    for s in 0..4 {
        let dist = shortest(&graph, s * 997);
        for &d in &dist {
            total += d;
            farthest = farthest.max(d);
        }
    }
    println!("{}", farthest);
    println!("{}", total);
}
