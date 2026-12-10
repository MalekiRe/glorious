fn main() {
    let n = std::hint::black_box(2000000);
    let mut s = String::new();
    for i in 0..n { s.push('a'); if i % 10 == 0 { s.push_str("xyz"); } }
    let count = s.chars().filter(|c| *c == 'x').count();
    println!("{}", count + s.len());
}
