fn main() {
    let n = std::hint::black_box(5usize);
    let mut x = vec![0.0, 4.84, 8.34, 12.89, 15.37f64];
    let mut y = vec![0.0, -1.16, 4.12, -15.11, -25.91f64];
    let mut z = vec![0.0, -0.10, -0.40, -0.22, 0.17f64];
    let mut vx = vec![0.0, 0.60, -1.01, 1.08, 0.97f64];
    let mut vy = vec![0.0, 2.81, 1.82, 0.86, 0.59f64];
    let mut vz = vec![0.0, -0.02, 0.008, -0.01, -0.03f64];
    let m = vec![39.47, 0.037, 0.011, 0.0017, 0.002f64];
    let dt = 0.01;
    for _ in 0..1000000 {
        for i in 0..n { for j in i + 1..n {
            let dx = x[i] - x[j]; let dy = y[i] - y[j]; let dz = z[i] - z[j];
            let d2 = dx * dx + dy * dy + dz * dz;
            let mag = dt / (d2 * d2.sqrt());
            vx[i] = vx[i] - dx * m[j] * mag; vy[i] = vy[i] - dy * m[j] * mag; vz[i] = vz[i] - dz * m[j] * mag;
            vx[j] = vx[j] + dx * m[i] * mag; vy[j] = vy[j] + dy * m[i] * mag; vz[j] = vz[j] + dz * m[i] * mag;
        } }
        for k in 0..n { x[k] = x[k] + dt * vx[k]; y[k] = y[k] + dt * vy[k]; z[k] = z[k] + dt * vz[k]; }
    }
    println!("{}", ((x[0] + y[1] + z[2] + vx[3] + vy[4]) * 1000000.0) as i64);
}
