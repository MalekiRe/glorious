// A compressor in the manner of DEFLATE: 3 MB of generated English-like
// text is compressed by LZ77 (hash chains over a 32 KB window, greedy
// matches of 3 to 258 bytes) and Huffman coding (codes built with a binary
// heap, made canonical, packed into bytes), then decompressed bit by bit
// and compared with the original.
use std::cmp::Reverse;
use std::collections::BinaryHeap;

struct Rng {
    state: i64,
}
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
    fn below(&mut self, n: i64) -> i64 {
        self.next() % n
    }
}

const WINDOW: usize = 32768;
const MIN_MATCH: usize = 3;
const MAX_MATCH: usize = 258;
const MAX_CHAIN: usize = 32;
// Literals 0-255, the end 256, lengths 257-512; distances by their bits.
const SYMBOLS: usize = 513;
const DISTANCES: usize = 16;

// ---- The input: words made of syllables, some far more often than others.

fn generate(rng: &mut Rng, size: usize) -> Vec<u8> {
    let syllables = ["the", "an", "re", "in", "on", "at", "er", "es", "ti", "ar", "ou", "ing", "ion", "ent", "al", "st", "ch", "qu", "ly", "ness"];
    let mut words: Vec<String> = Vec::new();
    for _ in 0..2000 {
        let parts = 1 + rng.below(3);
        let mut word = String::new();
        for _ in 0..parts {
            word.push_str(syllables[rng.below(20) as usize]);
        }
        words.push(word);
    }
    let mut out: Vec<u8> = Vec::with_capacity(size + 100);
    let mut sentence = 0;
    while out.len() < size {
        let length = 4 + rng.below(12);
        for k in 0..length {
            let a = rng.below(2000);
            let b = rng.below(2000);
            let word = words[(a * b / 2000) as usize].as_bytes();
            for (i, &c) in word.iter().enumerate() {
                out.push(if k == 0 && i == 0 { c.to_ascii_uppercase() } else { c });
            }
            out.push(if k + 1 == length {
                b'.'
            } else if rng.below(10) == 0 {
                b','
            } else {
                b' '
            });
            if k + 1 < length && out[out.len() - 1] == b',' {
                out.push(b' ');
            }
        }
        sentence += 1;
        out.push(if sentence % 6 == 0 { b'\n' } else { b' ' });
    }
    out
}

// ---- LZ77.

struct Tokens {
    symbols: Vec<usize>,
    distances: Vec<usize>,
    matches: usize,
}

fn hash(data: &[u8], i: usize) -> usize {
    (((data[i] as usize) << 10) ^ ((data[i + 1] as usize) << 5) ^ data[i + 2] as usize) & (WINDOW - 1)
}

fn lz77(data: &[u8]) -> Tokens {
    let n = data.len();
    let mut head = vec![usize::MAX; WINDOW];
    let mut prev = vec![usize::MAX; WINDOW];
    let mut t = Tokens { symbols: Vec::new(), distances: Vec::new(), matches: 0 };
    let mut pos = 0;
    while pos < n {
        let mut best_len = 0;
        let mut best_dist = 0;
        if pos + 2 < n {
            let longest = (n - pos).min(MAX_MATCH);
            let mut cand = head[hash(data, pos)];
            let mut chain = 0;
            while cand != usize::MAX && pos - cand < WINDOW && chain < MAX_CHAIN && best_len < longest {
                if data[cand + best_len] == data[pos + best_len] {
                    let len = data[cand..cand + longest].iter().zip(&data[pos..pos + longest]).take_while(|(a, b)| a == b).count();
                    if len > best_len {
                        best_len = len;
                        best_dist = pos - cand;
                    }
                }
                cand = prev[cand & (WINDOW - 1)];
                chain += 1;
            }
        }
        let advance = if best_len >= MIN_MATCH {
            t.symbols.push(257 + best_len - MIN_MATCH);
            t.distances.push(best_dist);
            t.matches += 1;
            best_len
        } else {
            t.symbols.push(data[pos] as usize);
            t.distances.push(0);
            1
        };
        for p in pos..pos + advance {
            if p + 2 < n {
                let h = hash(data, p);
                prev[p % WINDOW] = head[h];
                head[h] = p;
            }
        }
        pos += advance;
    }
    t.symbols.push(256);
    t.distances.push(0);
    t
}

// A distance's code (how many bits it needs, less one) and its extra bits.
fn distance_code(dist: usize) -> u32 {
    usize::BITS - (dist - 1).leading_zeros()
}

// ---- Huffman codes.

// Each symbol's code length, from how often it is used.
fn code_lengths(freq: &[u64]) -> Vec<u32> {
    let n = freq.len();
    let mut lengths = vec![0u32; n];
    let mut parent = vec![0usize; 2 * n + 2];
    let mut heap = BinaryHeap::new();
    for (s, &f) in freq.iter().enumerate() {
        if f > 0 {
            heap.push(Reverse((f, s)));
        }
    }
    // A symbol alone still needs a code of one bit: it is given a partner
    // that is never used.
    let mut next = n;
    if heap.len() == 1 {
        heap.push(Reverse((0, n)));
        next = n + 1;
    }
    while heap.len() > 1 {
        let Reverse((wa, a)) = heap.pop().unwrap();
        let Reverse((wb, b)) = heap.pop().unwrap();
        parent[a] = next;
        parent[b] = next;
        heap.push(Reverse((wa + wb, next)));
        next += 1;
    }
    // Parents come after their children: depths from the root down.
    let mut depth = vec![0u32; next];
    for id in (0..next - 1).rev() {
        if id >= n || freq[id] > 0 {
            depth[id] = depth[parent[id]] + 1;
        }
    }
    for s in 0..n {
        if freq[s] > 0 {
            lengths[s] = depth[s];
        }
    }
    lengths
}

// Canonical codes: by length, then by symbol.
fn canonical(lengths: &[u32]) -> Vec<u64> {
    let longest = *lengths.iter().max().unwrap() as usize;
    let mut count = vec![0u64; longest + 1];
    for &l in lengths {
        count[l as usize] += 1;
    }
    count[0] = 0;
    let mut next = vec![0u64; longest + 2];
    let mut code = 0;
    for bits in 1..=longest {
        code = (code + count[bits - 1]) << 1;
        next[bits] = code;
    }
    lengths
        .iter()
        .map(|&l| {
            if l == 0 {
                return 0;
            }
            let c = next[l as usize];
            next[l as usize] += 1;
            c
        })
        .collect()
}

// ---- Bits, most significant first.

struct BitWriter {
    out: Vec<u8>,
    acc: u64,
    bits: u32,
}

impl BitWriter {
    fn write(&mut self, value: u64, bits: u32) {
        self.acc = (self.acc << bits) | value;
        self.bits += bits;
        while self.bits >= 8 {
            self.bits -= 8;
            self.out.push((self.acc >> self.bits) as u8);
        }
        self.acc &= (1 << self.bits) - 1;
    }
    fn finish(&mut self) {
        if self.bits > 0 {
            self.write(0, 8 - self.bits);
        }
    }
}

struct BitReader<'a> {
    data: &'a [u8],
    at: usize,
}

impl BitReader<'_> {
    fn bit(&mut self) -> u64 {
        let b = (self.data[self.at >> 3] >> (7 - (self.at & 7))) & 1;
        self.at += 1;
        b as u64
    }
    fn bits(&mut self, n: u32) -> u64 {
        let mut v = 0;
        for _ in 0..n {
            v = (v << 1) | self.bit();
        }
        v
    }
}

// What decoding needs: how many codes of each length, and the symbols in
// canonical order.
struct Decoder {
    count: Vec<u64>,
    symbols: Vec<usize>,
}

fn decoder(lengths: &[u32]) -> Decoder {
    let mut count = vec![0u64; 64];
    for &l in lengths {
        count[l as usize] += 1;
    }
    count[0] = 0;
    let mut offsets = vec![0u64; 64];
    for l in 1..63 {
        offsets[l + 1] = offsets[l] + count[l];
    }
    let mut symbols = vec![0usize; lengths.len()];
    for (s, &l) in lengths.iter().enumerate() {
        if l > 0 {
            symbols[offsets[l as usize] as usize] = s;
            offsets[l as usize] += 1;
        }
    }
    Decoder { count, symbols }
}

fn decode(d: &Decoder, r: &mut BitReader) -> usize {
    let mut code = 0;
    let mut first = 0;
    let mut index = 0;
    for len in 1..64 {
        code |= r.bit();
        let count = d.count[len];
        if code - first < count {
            return d.symbols[(index + code - first) as usize];
        }
        index += count;
        first = (first + count) << 1;
        code <<= 1;
    }
    panic!("a bad code")
}

// ---- The whole.

fn compress(data: &[u8]) -> (Vec<u8>, usize) {
    let t = lz77(data);
    let mut freq = vec![0u64; SYMBOLS];
    let mut dist_freq = vec![0u64; DISTANCES];
    for (&sym, &dist) in t.symbols.iter().zip(&t.distances) {
        freq[sym] += 1;
        if dist > 0 {
            dist_freq[distance_code(dist) as usize] += 1;
        }
    }
    let lengths = code_lengths(&freq);
    let dist_lengths = code_lengths(&dist_freq);
    let codes = canonical(&lengths);
    let dist_codes = canonical(&dist_lengths);
    let mut w = BitWriter { out: Vec::new(), acc: 0, bits: 0 };
    w.write(data.len() as u64, 32);
    for &l in lengths.iter().chain(&dist_lengths) {
        w.write(l as u64, 6);
    }
    for (&sym, &dist) in t.symbols.iter().zip(&t.distances) {
        w.write(codes[sym], lengths[sym]);
        if dist > 0 {
            let c = distance_code(dist);
            w.write(dist_codes[c as usize], dist_lengths[c as usize]);
            if c > 1 {
                w.write((dist - 1 - (1 << (c - 1))) as u64, c - 1);
            }
        }
    }
    w.finish();
    (w.out, t.matches)
}

fn decompress(packed: &[u8]) -> Vec<u8> {
    let mut r = BitReader { data: packed, at: 0 };
    let size = r.bits(32) as usize;
    let lengths: Vec<u32> = (0..SYMBOLS).map(|_| r.bits(6) as u32).collect();
    let dist_lengths: Vec<u32> = (0..DISTANCES).map(|_| r.bits(6) as u32).collect();
    let symbols = decoder(&lengths);
    let distances = decoder(&dist_lengths);
    let mut out: Vec<u8> = Vec::with_capacity(size);
    loop {
        let sym = decode(&symbols, &mut r);
        if sym < 256 {
            out.push(sym as u8);
        } else if sym == 256 {
            break;
        } else {
            let len = sym - 257 + MIN_MATCH;
            let c = decode(&distances, &mut r) as u32;
            let dist = if c > 1 { 1 + (1 << (c - 1)) + r.bits(c - 1) as usize } else { c as usize + 1 };
            let from = out.len() - dist;
            for i in 0..len {
                let b = out[from + i];
                out.push(b);
            }
        }
    }
    out
}

fn adler32(data: &[u8]) -> u64 {
    let mut a = 1;
    let mut b = 0;
    for &x in data {
        a = (a + x as u64) % 65521;
        b = (b + a) % 65521;
    }
    b * 65536 + a
}

fn main() {
    let mut rng = Rng { state: 271828 };
    let data = generate(&mut rng, 3000000);
    println!("{}", data.len());
    println!("{}", adler32(&data));
    let (packed, matches) = compress(&data);
    println!("{}", matches);
    println!("{}", packed.len());
    let back = decompress(&packed);
    let same = back.len() == data.len() && adler32(&back) == adler32(&data) && back == data;
    println!("{}", same as i64);
}
