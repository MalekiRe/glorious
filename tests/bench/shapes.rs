enum Shape { Circle(i64), Rect(i64, i64), Tri(i64, i64, i64) }
fn area(s: &Shape) -> i64 { match s { Shape::Circle(r) => 3 * r * r, Shape::Rect(w, h) => w * h, Shape::Tri(a, b, c) => a + b + c } }
fn main() {
    let n = std::hint::black_box(1000000i64);
    let mut v = Vec::new();
    for i in 0..n { let k = i % 3; if k == 0 { v.push(Shape::Circle(i % 10)) } else if k == 1 { v.push(Shape::Rect(i % 7, i % 5)) } else { v.push(Shape::Tri(1, 2, i % 4)) } }
    let mut total = 0i64;
    for _ in 0..20 { for s in &v { total += area(s); } }
    println!("{}", total);
}
