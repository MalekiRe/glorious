// Pure FIPS 180-4 SHA-256 + binary Merkle tree over 16,384 leaves chained
// across 6 epochs: exercises u32 wrapping arithmetic, rotations, shifts, XOR/AND,
// fixed [u32; 64] message schedules, and big-endian byte packing.

const LEAVES: usize = 16384;
const EPOCHS: i64 = 6;

const SHA256_K: [u32; 64] = [
    1116352408, 1899447441, 3049323471, 3921009573,
    961987163,  1508970993, 2453635748, 2870763221,
    3624381080, 310598401,  607225278,  1426881987,
    1925078388, 2162078206, 2614888103, 3248222580,
    3835390401, 4022224774, 264347078,  604807628,
    770255983,  1249150122, 1555081692, 1996064986,
    2554220882, 2821834349, 2952996808, 3210313671,
    3336571891, 3584528711, 113926993,  338241895,
    666307205,  773529912,  1294757372, 1396182291,
    1695183700, 1986661051, 2177026350, 2456956037,
    2730485921, 2820302411, 3259730800, 3345764771,
    3516065817, 3600352804, 4094571909, 275423344,
    430227734,  506948616,  659060556,  883997877,
    958139571,  1322822218, 1537002063, 1747873779,
    1955562222, 2024104815, 2227730452, 2361852424,
    2428436474, 2756734187, 3204031479, 3329325298,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64], k: &[u32; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        let j = i * 4;
        w[i] = ((block[j] as u32) << 24)
            | ((block[j + 1] as u32) << 16)
            | ((block[j + 2] as u32) << 8)
            | (block[j + 3] as u32);
    }
    for i in 16..64 {
        let wm15 = w[i - 15];
        let wm2 = w[i - 2];
        let s0 = wm15.rotate_right(7) ^ wm15.rotate_right(18) ^ (wm15 >> 3);
        let s1 = wm2.rotate_right(17) ^ wm2.rotate_right(19) ^ (wm2 >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7].wrapping_add(s1));
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    for r in 0..64 {
        let ep1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(ep1).wrapping_add(ch.wrapping_add(k[r])).wrapping_add(w[r]);
        let ep0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = ep0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

fn sha256_64(msg: &[u8; 64], k: &[u32; 64]) -> [u8; 32] {
    let mut state: [u32; 8] = [
        1779033703, 3144134277, 1013904242, 2773480762,
        1359893119, 2600822924, 528734635,  1541459225,
    ];
    sha256_compress(&mut state, msg, k);

    let mut pad = [0u8; 64];
    pad[0] = 128;
    pad[62] = 2;
    pad[63] = 0;
    sha256_compress(&mut state, &pad, k);

    let mut out = [0u8; 32];
    for i in 0..8 {
        let word = state[i];
        out[i * 4] = ((word >> 24) & 255) as u8;
        out[i * 4 + 1] = ((word >> 16) & 255) as u8;
        out[i * 4 + 2] = ((word >> 8) & 255) as u8;
        out[i * 4 + 3] = (word & 255) as u8;
    }
    out
}

fn merkle_epoch(seed_root: &[u8; 32], epoch: i64, k: &[u32; 64]) -> [u8; 32] {
    let mut level = Vec::with_capacity(LEAVES);
    let mut block = [0u8; 64];

    for i in 0..LEAVES {
        for j in 0..32 {
            let mix = ((epoch * 131 + i as i64 * 17 + j as i64 * 31) & 255) as u8;
            block[j] = seed_root[j] ^ mix;
            block[j + 32] = ((seed_root[31 - j] as i64 + i as i64 + j as i64 * 7) & 255) as u8;
        }
        level.push(sha256_64(&block, k));
    }

    let mut next_level = Vec::with_capacity(LEAVES / 2);
    while level.len() > 1 {
        next_level.clear();
        let pairs = level.len() / 2;
        for p in 0..pairs {
            let left = &level[p * 2];
            let right = &level[p * 2 + 1];
            block[..32].copy_from_slice(left);
            block[32..].copy_from_slice(right);
            next_level.push(sha256_64(&block, k));
        }
        level.clear();
        level.extend_from_slice(&next_level);
    }
    level[0]
}

fn main() {
    let k = SHA256_K;
    let mut root = [0u8; 32];
    for i in 0..32 { root[i] = ((i * 7 + 13) % 256) as u8; }

    for ep in 0..EPOCHS {
        root = merkle_epoch(&root, ep, &k);
    }

    let w0 = (root[0] as i64) * 16777216 + (root[1] as i64) * 65536 + (root[2] as i64) * 256 + (root[3] as i64);
    let w1 = (root[4] as i64) * 16777216 + (root[5] as i64) * 65536 + (root[6] as i64) * 256 + (root[7] as i64);
    let mut checksum: i64 = 0;
    for &b in &root {
        checksum = (checksum * 31 + b as i64) & 1099511627775;
    }
    println!("{}", w0);
    println!("{}", w1);
    println!("{}", checksum);
}
