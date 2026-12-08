// 1D Radix-2 Cooley-Tukey FFT in f64: bit-reversal permutation, iterative
// butterfly stages with trigonometric twiddle factors, forward and inverse
// transforms over N = 65536 repeated across perturbed signals; spectral and
// roundtrip checksums.

const PI: f64 = 3.14159265358979323846;

struct Rng { state: i64 }
impl Rng {
    fn next(&mut self) -> i64 {
        self.state = (self.state * 1103515245 + 12345) & 2147483647;
        self.state
    }
    fn unit(&mut self) -> f64 {
        (self.next() / 64 % 2001 - 1000) as f64 / 1000.0
    }
}

fn fft(re: &mut [f64], im: &mut [f64], inverse: bool) {
    let n = re.len();
    // Bit-reversal permutation.
    let mut j: usize = 0;
    for i in 1..n {
        let mut bit = n / 2;
        while j >= bit {
            j -= bit;
            bit /= 2;
        }
        j += bit;
        if i < j {
            re.swap(i, j);
            im.swap(i, j);
        }
    }

    // Iterative Cooley-Tukey butterfly stages.
    let mut len: usize = 2;
    while len <= n {
        let half = len / 2;
        let ang = (if inverse { 2.0 } else { -2.0 }) * PI / (len as f64);
        let wlen_re = ang.cos();
        let wlen_im = ang.sin();
        let mut start: usize = 0;
        while start < n {
            let mut w_re = 1.0;
            let mut w_im = 0.0;
            for k in 0..half {
                let a = start + k;
                let b = a + half;
                let u_re = re[a];
                let u_im = im[a];
                let br = re[b];
                let bi = im[b];
                let v_re = br * w_re - bi * w_im;
                let v_im = br * w_im + bi * w_re;
                re[a] = u_re + v_re;
                im[a] = u_im + v_im;
                re[b] = u_re - v_re;
                im[b] = u_im - v_im;
                let nw_re = w_re * wlen_re - w_im * wlen_im;
                w_im = w_re * wlen_im + w_im * wlen_re;
                w_re = nw_re;
            }
            start += len;
        }
        len *= 2;
    }

    if inverse {
        let inv_n = 1.0 / (n as f64);
        for k in 0..n {
            re[k] *= inv_n;
            im[k] *= inv_n;
        }
    }
}

fn main() {
    let n: usize = 65536;
    let reps: i64 = 24;
    let mut rng = Rng { state: 1337 };
    let mut orig_re = Vec::with_capacity(n);
    let mut orig_im = Vec::with_capacity(n);
    let mut re = Vec::with_capacity(n);
    let mut im = Vec::with_capacity(n);
    for _ in 0..n {
        let xr = rng.unit();
        let xi = rng.unit();
        orig_re.push(xr);
        orig_im.push(xi);
        re.push(xr);
        im.push(xi);
    }

    let mut spec_energy = 0.0;
    let mut roundtrip_err = 0.0_f64;
    let mut sample_acc = 0.0;
    for r in 0..reps {
        fft(&mut re, &mut im, false);
        let mut k: usize = 0;
        while k < n {
            spec_energy += (re[k] * re[k] + im[k] * im[k]).sqrt();
            k += 17;
        }
        sample_acc += re[(r as usize * 997 + 13) % n] - im[(r as usize * 503 + 7) % n];

        fft(&mut re, &mut im, true);
        for k in 0..n {
            let dr = (re[k] - orig_re[k]).abs();
            let di = (im[k] - orig_im[k]).abs();
            if dr + di > roundtrip_err { roundtrip_err = dr + di; }
            let next_r = orig_re[(k + 131) % n] * 0.999 + 0.001 * re[k];
            let next_i = orig_im[(k + 257) % n] * 0.999 - 0.001 * im[k];
            orig_re[k] = next_r;
            orig_im[k] = next_i;
            re[k] = next_r;
            im[k] = next_i;
        }
    }

    println!("{}", (spec_energy * 100.0) as i64);
    println!("{}", roundtrip_err < 0.000001);
    println!("{}", (sample_acc * 100000.0) as i64);
}
