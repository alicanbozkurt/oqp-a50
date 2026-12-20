//! Generate cut-selection hints for the Lean census. No trusted code.
//! Each row has a stop bit, followed either by a violated cut, or by one
//! 10-bit upper-bound witness per remaining cell. A disjunction stores the
//! bit length of the left branch in 24 bits. Lower offsets come first.
use std::io::{self, Write};
type Row = [usize; 10];
const LIMIT: [usize; 47] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10,
    10, 11, 12, 12, 13, 14, 15, 16, 16, 17, 18, 19, 20, 21, 22, 23,
];
#[derive(Default)]
struct Tape(Vec<u8>);
impl Tape {
    fn push(&mut self, x: usize, n: usize) {
        assert!(x < 1usize << n);
        self.0.extend((0..n).map(|i| (x >> i & 1) as u8));
    }
    fn close(&mut self, pos: usize) {
        let n = self.0.len() - pos - 24;
        assert!(n < 1 << 24);
        for i in 0..24 {
            self.0[pos + i] = (n >> i & 1) as u8;
        }
    }
    fn hex(&self) -> String {
        self.0
            .chunks(4)
            .rev()
            .map(|chunk| {
                let val = chunk.iter().rev().fold(0u32, |v, &x| v * 2 + x as u32);
                char::from_digit(val, 16).unwrap()
            })
            .collect()
    }
}
struct State {
    rows: bool,
    d: Row,
    a: [Row; 10],
    limits: [usize; 1024],
    known: [usize; 1024],
    tape: Tape,
    count: usize,
    work: usize,
}
impl State {
    fn visit(&mut self, i: usize, need: Row) {
        if i == 10 {
            assert_eq!(need, [0; 10]);
            self.count += 1;
            if self.rows {
                let mut line = String::with_capacity(55);
                for r in 0..10 {
                    for c in r..10 {
                        let value = self.a[r][c] / if r == c { 2 } else { 1 };
                        line.push(char::from_digit(value as u32, 16).unwrap());
                    }
                }
                println!("{line}");
            }
            return;
        }
        let mut caps = [0usize; 10];
        let mut masks = [0; 10];
        let mut tie = [false; 10];
        let bit = 1usize << i;
        let mut to_i = [0; 512];
        for m in 1..bit {
            to_i[m] = to_i[m & (m - 1)] + self.a[m.trailing_zeros() as usize][i];
        }
        for j in i..10 {
            let jb = 1usize << j;
            let mut links = [0; 512];
            let mut top = 46;
            for m in 0..bit {
                if m > 0 {
                    links[m] = links[m & (m - 1)] + self.a[m.trailing_zeros() as usize][j];
                }
                let z = self.known[m] + links[m];
                let s = m | jb | bit;
                let v = z + if i == j { 0 } else { to_i[m] };
                if z > self.limits[m | jb] || v > self.limits[s] {
                    let fail = if z > self.limits[m | jb] { m | jb } else { s };
                    self.tape.push(2 * fail + 1, 11);
                    return;
                }
                if self.limits[s] - v < top {
                    top = self.limits[s] - v;
                    masks[j] = s;
                }
            }
            caps[j] = if i == j {
                2 * (top.min(need[i] / 2))
            } else {
                top.min(need[j])
            };
            tie[j] = j > i + 1
                && self.d[j] == self.d[j - 1]
                && (0..i).all(|k| self.a[k][j] == self.a[k][j - 1]);
        }
        self.tape.push(0, 1);
        for &m in &masks[i..] {
            self.tape.push(m, 10);
        }
        let mut tail = [0; 11];
        for j in (i..10).rev() {
            tail[j] = tail[j + 1] + caps[j];
        }
        self.expand(i, i, need, &caps, &tail, &tie, &to_i);
    }
    fn expand(
        &mut self,
        i: usize,
        j: usize,
        mut need: Row,
        caps: &Row,
        tail: &[usize; 11],
        tie: &[bool; 10],
        to_i: &[usize; 512],
    ) {
        if j == 10 {
            assert_eq!(need[i], 0);
            for m in 0..1 << i {
                self.known[m | (1 << i)] = self.known[m] + to_i[m] + self.a[i][i] / 2;
            }
            self.visit(i + 1, need);
            return;
        }
        self.work += 1;
        let step = if i == j { 2 } else { 1 };
        let lo = (need[i].saturating_sub(tail[j + 1]) + step - 1) / step;
        let mut hi = caps[j].min(need[i]);
        if tie[j] {
            hi = hi.min(self.a[i][j - 1]);
        }
        let hi = hi / step;
        for x in lo..=hi {
            let pos = self.tape.0.len();
            if x < hi {
                self.tape.push(0, 24);
            }
            self.a[i][j] = step * x;
            need[i] -= step * x;
            if i != j {
                need[j] -= x;
            }
            self.expand(i, j + 1, need, caps, tail, tie, to_i);
            if x < hi {
                self.tape.close(pos);
            }
            need[i] += step * x;
            if i != j {
                need[j] += x;
            }
        }
    }
}
fn profile(i: usize, mut d: Row, r: usize, budget: usize, w: &mut impl Write) {
    if i < 10 {
        let lo = if i == 0 { 0 } else { d[i - 1].max(2) };
        for k in lo..=r / (10 - i) {
            let cost = if i == 0 {
                0
            } else {
                match k {
                    2 => 3,
                    3 => 2,
                    _ => 0,
                }
            };
            if cost > budget {
                continue;
            }
            d[i] = k;
            profile(i + 1, d, r - k, budget - cost, w);
        }
    } else if r == 0 {
        let mut s = State {
            d,
            a: [[0; 10]; 10],
            limits: [0; 1024],
            known: [0; 1024],
            tape: Tape::default(),
            rows: std::env::args().any(|s| s == "--rows"),
            count: 0,
            work: 0,
        };
        let mut v = [0usize; 1024];
        for m in 1usize..1024 {
            v[m] = v[m & (m - 1)] + d[m.trailing_zeros() as usize];
            s.limits[m] = LIMIT[v[m]];
        }
        s.visit(0, d);
        if s.rows {
            return;
        }
        let enc = d.iter().rev().fold(0usize, |v, &x| 64 * v + x);
        writeln!(w, "{} {} {} {}", enc, s.count, s.work, s.tape.hex()).unwrap();
    }
}
fn main() {
    let mut w = io::BufWriter::new(io::stdout().lock());
    profile(0, [0; 10], 46, 17, &mut w);
    w.flush().unwrap();
}
