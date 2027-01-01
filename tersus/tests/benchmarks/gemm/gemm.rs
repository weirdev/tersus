use std::{env, io::{self, Write}, time::Instant};
const TILE: usize = 32;

fn input(n: usize, mut state: u64) -> Vec<f64> {
    let mut m = Vec::with_capacity(n * n);
    for _ in 0..n*n {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let x = (state >> 40) as i64 - 8388608;
        m.push(x as f64 * (1.0 / 8388608.0));
    }
    m
}

fn gemm(a: &[f64], b: &[f64], c: &mut [f64], n: usize) {
    for ib in (0..n).step_by(TILE) {
        for kb in (0..n).step_by(TILE) {
            for jb in (0..n).step_by(TILE) {
                for i in ib..ib+TILE {
                    let ci = i*n + jb;
                    let dst = &mut c[ci..ci+TILE];
                    for k in kb..kb+TILE {
                        let x = a[i*n+k];
                        let bj = k*n + jb;
                        let src = &b[bj..bj+TILE];
                        for j in 0..TILE {
                            dst[j] = dst[j] + x * src[j];
                        }
                    }
                }
            }
        }
    }
}

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let n: usize = args[1].parse().unwrap();
    let seed: u64 = args[2].parse().unwrap();
    assert!(n > 0 && n <= 2048 && n % TILE == 0);
    let a = input(n,seed);
    let b = input(n,seed ^ 0x13579bdf2468ace0);
    let mut c = Vec::with_capacity(n*n);
    c.resize(n*n, std::hint::black_box(0.0));
    let t0 = Instant::now();
    gemm(&a, &b, &mut c, n);
    let kernel_ns = t0.elapsed().as_nanos();
    let mut hash = 0xcbf29ce484222325u64;
    for x in &c { hash = (hash ^ x.to_bits()).wrapping_mul(0x100000001b3); }
    let mut stdout = io::BufWriter::new(io::stdout().lock());
    writeln!(stdout, "{}", hash as i64)?;
    if args.get(3).is_some_and(|s| s == "time") { writeln!(stdout, "{kernel_ns}")?; }
    if args.get(3).is_some_and(|s| s == "audit") {
        for x in &c { writeln!(stdout, "{}", x.to_bits() as i64)?; }
    }
    Ok(())
}
