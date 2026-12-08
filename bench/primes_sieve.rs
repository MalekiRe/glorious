// Segmented Sieve of Eratosthenes up to 60,000,000 using L1-sized 32 KiB
// `Vec<u8>` segments and tight strided odd-multiple marking loops.

const LIMIT: usize = 60_000_000;
const SEG_SIZE: usize = 32768;

fn isqrt(n: usize) -> usize {
    let mut x = n;
    let mut y = (x + 1) / 2;
    while y < x {
        x = y;
        y = (x + n / x) / 2;
    }
    x
}

fn main() {
    let root = isqrt(LIMIT);
    let mut small = vec![0u8; root + 1];

    let mut i: usize = 2;
    while i * i <= root {
        if small[i] == 0 {
            let mut j = i * i;
            while j <= root {
                small[j] = 1;
                j += i;
            }
        }
        i += 1;
    }

    let mut primes = Vec::new();
    let mut p: usize = 3;
    while p <= root {
        if small[p] == 0 { primes.push(p); }
        p += 2;
    }

    let mut seg = vec![0u8; SEG_SIZE];
    let mut count: i64 = 1; // prime 2
    let mut last_prime: i64 = 2;
    let mut checksum: i64 = 2;

    let mut low: usize = 3;
    while low <= LIMIT {
        let high = (low + SEG_SIZE - 1).min(LIMIT);
        let seg_len = high - low + 1;

        seg[..seg_len].fill(0);

        for &pr in &primes {
            let p2 = pr * pr;
            if p2 > high { break; }
            let mut start = if p2 >= low { p2 } else { ((low + pr - 1) / pr) * pr };
            if start % 2 == 0 { start += pr; }
            let step = pr * 2;
            let mut j = start - low;
            while j < seg_len {
                seg[j] = 1;
                j += step;
            }
        }

        let mut off: usize = if low % 2 == 0 { 1 } else { 0 };
        while off < seg_len {
            if seg[off] == 0 {
                let val = (low + off) as i64;
                count += 1;
                last_prime = val;
                checksum = (checksum * 31 + val) & 1099511627775;
            }
            off += 2;
        }

        low += SEG_SIZE;
    }

    println!("{}", count);
    println!("{}", last_prime);
    println!("{}", checksum);
}
