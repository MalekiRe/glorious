// Sliding-window hash-chain LZ77 compressor and decompressor: compresses ~2.5 MB
// of synthetic structured text using a 32 KiB window and 3-byte rolling hash
// chains, decompresses back, verifies byte-for-byte roundtrip equality, and
// prints compressed size and checksum.

const WIN_SIZE: usize = 32768;
const WIN_MASK: usize = 32767;
const HASH_SIZE: usize = 32768;
const HASH_MASK: usize = 32767;
const MAX_CHAIN: i64 = 96;
const MIN_MATCH: usize = 3;
const MAX_MATCH: usize = 258;

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state / 16
    }
}

fn push_digits(dst: &mut Vec<u8>, mut n: i64) {
    if n == 0 {
        dst.push(b'0');
    } else {
        let mut buf = [0u8; 20];
        let mut len = 0;
        while n > 0 {
            buf[len] = (48 + n % 10) as u8;
            n /= 10;
            len += 1;
        }
        while len > 0 {
            len -= 1;
            dst.push(buf[len]);
        }
    }
}

fn generate_input(rng: &mut Rng, target_bytes: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(target_bytes + 128);
    let methods = ["GET", "POST", "PUT", "DELETE"];
    let paths = ["/api/v1/users/", "/api/v1/orders/", "/api/v2/items/", "/static/assets/bundle-"];
    let agents = ["Mozilla/5.0 (X11; Linux x86_64)", "curl/8.4.0", "BenchClient/2.1"];
    let mut seq: i64 = 0;
    while out.len() < target_bytes {
        out.extend_from_slice(b"{\"seq\":");
        push_digits(&mut out, seq);
        out.extend_from_slice(b",\"method\":\"");
        out.extend_from_slice(methods[(rng.next() % 4) as usize].as_bytes());
        out.extend_from_slice(b"\",\"path\":\"");
        out.extend_from_slice(paths[(rng.next() % 4) as usize].as_bytes());
        push_digits(&mut out, rng.next() % 500);
        out.extend_from_slice(b"\",\"status\":");
        let st = rng.next() % 10;
        if st < 7 { out.extend_from_slice(b"200"); }
        else if st < 9 { out.extend_from_slice(b"404"); }
        else { out.extend_from_slice(b"500"); }
        out.extend_from_slice(b",\"latency_us\":");
        push_digits(&mut out, 100 + rng.next() % 4000);
        out.extend_from_slice(b",\"agent\":\"");
        out.extend_from_slice(agents[(rng.next() % 3) as usize].as_bytes());
        out.extend_from_slice(b"\",\"tag\":\"");
        let tag_len = 4 + rng.next() % 10;
        for _ in 0..tag_len { out.push((97 + rng.next() % 12) as u8); }
        out.extend_from_slice(b"\"}\n");
        seq += 1;
    }
    out
}

#[inline]
fn hash3(b0: u8, b1: u8, b2: u8) -> usize {
    (((b0 as usize) << 10) ^ ((b1 as usize) << 5) ^ (b2 as usize)) & HASH_MASK
}

fn compress(src: &[u8]) -> Vec<u8> {
    let n = src.len();
    let mut out = Vec::with_capacity(n / 2 + 64);
    let mut head = vec![-1i32; HASH_SIZE];
    let mut prev = vec![-1i32; WIN_SIZE];

    out.push((n & 255) as u8);
    out.push(((n >> 8) & 255) as u8);
    out.push(((n >> 16) & 255) as u8);
    out.push(((n >> 24) & 255) as u8);

    let mut pos: usize = 0;
    let mut flag_pos: usize = out.len();
    let mut flags: u8 = 0;
    let mut bit: u32 = 0;
    out.push(0);

    while pos < n {
        let mut best_len: usize = 0;
        let mut best_dist: usize = 0;

        if pos + MIN_MATCH <= n {
            let h = hash3(src[pos], src[pos + 1], src[pos + 2]);
            let mut cand = head[h] as i64;
            prev[pos & WIN_MASK] = head[h];
            head[h] = pos as i32;

            let min_pos = if pos > WIN_SIZE { pos - WIN_SIZE } else { 0 };
            let max_len = (n - pos).min(MAX_MATCH);
            let mut chain: i64 = 0;
            while cand >= min_pos as i64 && chain < MAX_CHAIN {
                let c = cand as usize;
                if src[c + best_len] == src[pos + best_len] && src[c] == src[pos] {
                    let mut mlen: usize = 0;
                    while mlen < max_len && src[c + mlen] == src[pos + mlen] {
                        mlen += 1;
                    }
                    if mlen >= MIN_MATCH && mlen > best_len {
                        best_len = mlen;
                        best_dist = pos - c;
                        if best_len == max_len { break; }
                    }
                }
                let next_c = prev[c & WIN_MASK] as i64;
                if next_c >= cand { break; }
                cand = next_c;
                chain += 1;
            }
        }

        if best_len >= MIN_MATCH {
            flags |= 1u8 << bit;
            let d = best_dist - 1;
            out.push((d & 255) as u8);
            out.push(((d >> 8) & 255) as u8);
            out.push((best_len - MIN_MATCH) as u8);

            for k in 1..best_len {
                let p = pos + k;
                if p + MIN_MATCH <= n {
                    let h = hash3(src[p], src[p + 1], src[p + 2]);
                    prev[p & WIN_MASK] = head[h];
                    head[h] = p as i32;
                }
            }
            pos += best_len;
        } else {
            out.push(src[pos]);
            pos += 1;
        }

        bit += 1;
        if bit == 8 {
            out[flag_pos] = flags;
            flags = 0;
            bit = 0;
            if pos < n {
                flag_pos = out.len();
                out.push(0);
            }
        }
    }
    if bit > 0 { out[flag_pos] = flags; }
    out
}

fn decompress(comp: &[u8]) -> Vec<u8> {
    let orig_len = (comp[0] as usize)
        | ((comp[1] as usize) << 8)
        | ((comp[2] as usize) << 16)
        | ((comp[3] as usize) << 24);
    let mut out = Vec::with_capacity(orig_len);
    let mut idx: usize = 4;
    let mut flags: u8 = 0;
    let mut bits_left: u32 = 0;

    while out.len() < orig_len {
        if bits_left == 0 {
            flags = comp[idx];
            idx += 1;
            bits_left = 8;
        }
        if (flags & 1) != 0 {
            let d = ((comp[idx] as usize) | ((comp[idx + 1] as usize) << 8)) + 1;
            let len = (comp[idx + 2] as usize) + MIN_MATCH;
            idx += 3;
            let start = out.len() - d;
            for k in 0..len {
                let b = out[start + k];
                out.push(b);
            }
        } else {
            out.push(comp[idx]);
            idx += 1;
        }
        flags >>= 1;
        bits_left -= 1;
    }
    out
}

fn main() {
    let mut rng = Rng { state: 9001 };
    let input = generate_input(&mut rng, 2500000);
    let comp = compress(&input);
    let decomp = decompress(&comp);

    let mut ok: i64 = if decomp.len() == input.len() { 1 } else { 0 };
    let mut checksum: i64 = 0;
    for i in 0..input.len() {
        if decomp[i] != input[i] { ok = 0; }
        checksum = (checksum * 31 + decomp[i] as i64) & 1099511627775;
    }
    let mut comp_hash: i64 = 0;
    for &b in &comp {
        comp_hash = (comp_hash * 131 + b as i64) & 1099511627775;
    }
    println!("{}", input.len());
    println!("{}", comp.len());
    println!("{}", ok);
    println!("{}", checksum ^ comp_hash);
}
