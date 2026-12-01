fn main() { let n = std::hint::black_box(50000000i64); let mut s = 0i64; let mut i = 0i64; while i < n { s = s + i * i % 7; i += 1; } println!("{}", s); }
