enum Tree { Leaf, Node(Box<Tree>, Box<Tree>) }
fn make(d: i64) -> Tree { if d == 0 { Tree::Node(Box::new(Tree::Leaf), Box::new(Tree::Leaf)) } else { Tree::Node(Box::new(make(d - 1)), Box::new(make(d - 1))) } }
fn check(t: &Tree) -> i64 { match t { Tree::Leaf => 0, Tree::Node(l, r) => 1 + check(l) + check(r) } }
fn main() {
    let mut total = 0;
    let mut d = std::hint::black_box(4);
    while d <= 18 {
        let iters = 1i64 << (20 - d);
        for _ in 0..iters { let t = make(d); total += check(&t); }
        d += 2;
    }
    println!("{}", total);
}
