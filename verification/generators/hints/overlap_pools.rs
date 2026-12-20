//! Generate the complete local arm pools used by GolayOverlapPool.
//! Input is one 45-hex-digit nine-group upper triangle per line. Slot
//! zero is empty. All field zeroes occupy the least significant lane.
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{self, BufRead, Write};

// One pendant cut. The independent Lean checker evaluates these bounds
// again from its admissibility table and the packed matrix.
const LIMIT: [usize; 47] = [
    0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 8, 8, 9, 9, 10, 10,
    11, 12, 12, 13, 14, 15, 16, 16, 17, 18, 19, 20, 21, 22, 22, 23,
];
fn get(v: usize, i: usize) -> usize {
    v >> (6 * i) & 63
}
struct Board {
    rows: [usize; 10],
    degree: [usize; 10],
    mask: [usize; 1024],
    volume: [usize; 1024],
    internal: [usize; 1024],
}
impl Board {
    fn read(line: &str) -> Self {
        assert_eq!(line.len(), 45);
        let mut it = line.chars();
        let mut rows = [0; 10];
        for i in 1..10 {
            for j in i..10 {
                let k = it.next().unwrap().to_digit(16).unwrap() as usize;
                rows[i] += k << (6 * j);
                rows[j] += k << (6 * i);
            }
        }
        let degree = rows.map(|v| v % 63);
        assert_eq!(degree.iter().sum::<usize>(), 46);
        assert_eq!(degree[0], 0);
        assert!(degree[1..].iter().all(|d| (2..=25).contains(d)));
        let mut b = Self {
            rows,
            degree,
            mask: [0; 1024],
            volume: [0; 1024],
            internal: [0; 1024],
        };
        for w in 1usize..1024 {
            let i = w.trailing_zeros() as usize;
            let r = w & (w - 1);
            b.mask[w] = b.mask[r] | (63 << (6 * i));
            b.volume[w] = b.volume[r] + degree[i];
            b.internal[w] = b.internal[r] + (rows[i] & b.mask[r]) % 63 + get(rows[i], i) / 2;
        }
        b
    }
    // Called only for sums q inside the packed row, digit by digit.
    fn reject(&self, i: usize, q: usize) -> Option<usize> {
        let other = self.rows[i] - q;
        // Toggling slot zero never changes a value, so even w suffice.
        for w in (0..1024).step_by(2) {
            if w >> i & 1 != 0 {
                continue;
            }
            for (offset, x) in [(0, q), (1024, other)] {
                if self.internal[w] + (x & self.mask[w]) % 63 > LIMIT[self.volume[w] + x % 63] {
                    return Some(offset + w);
                }
            }
        }
        None
    }
    fn pool(&self, i: usize) -> Pool {
        let u = self.rows[i];
        let d = self.degree[i];
        assert!(d >= 4);
        let exceed = |q| (0..10).find(|&j| get(q, j) > get(u, j));
        let mut bins = vec![BTreeSet::new(); d / 2 + 1];
        let mut rejects = BTreeMap::new();
        for j in 0..10 {
            if get(u, j) > 0 {
                bins[1].insert(1usize << (6 * j));
            }
        }
        for s in 2..=d / 2 {
            let mut found = BTreeSet::new();
            for l in 1..=s / 2 {
                for &x in &bins[l] {
                    for &y in &bins[s - l] {
                        let q = x + y;
                        if exceed(q).is_some() || found.contains(&q) || rejects.contains_key(&q) {
                            continue;
                        }
                        if let Some(w) = self.reject(i, q) {
                            rejects.insert(q, w);
                        } else {
                            found.insert(q);
                        }
                    }
                }
            }
            bins[s] = found;
        }
        let vals: Vec<_> = bins.into_iter().flatten().collect();
        let n = vals.len();
        let id: BTreeMap<_, _> = vals
            .iter()
            .copied()
            .enumerate()
            .map(|(k, x)| (x, k))
            .collect();
        assert_eq!(id.len(), n);
        assert!(n > 0 && 2058 + n <= 4096);
        let mut seeds = 0u128;
        for j in 0..10 {
            if get(u, j) > 0 {
                let z = id[&(1usize << (6 * j))];
                assert!(z < 256);
                seeds |= (z as u128) << (8 * j);
            }
        }
        let mut splits = vec![vec![]; n];
        let mut roots = vec![];
        let mut rules = vec![];
        for x in 0..n {
            for y in 0..=x {
                let q = vals[x] + vals[y];
                if let Some(j) = exceed(q) {
                    rules.push(2048 + j);
                    continue;
                }
                if let Some(&z) = id.get(&(u - q)) {
                    if y >= z {
                        roots.push((x, y, z));
                    }
                }
                if 2 * (q % 63) > d {
                    rules.push(0);
                } else if let Some(&z) = id.get(&q) {
                    splits[z].push((x, y));
                    rules.push(2058 + z);
                } else {
                    rules.push(rejects[&q]);
                }
            }
        }
        assert_eq!(rules.len(), n * (n + 1) / 2);
        Pool {
            vals,
            seeds,
            rules,
            splits,
            roots,
        }
    }
}
struct Pool {
    vals: Vec<usize>,
    seeds: u128,
    rules: Vec<usize>,
    splits: Vec<Vec<(usize, usize)>>,
    roots: Vec<(usize, usize, usize)>,
}
impl Pool {
    fn write(&self, i: usize, out: &mut String) {
        write!(out, " {i} {} ", self.vals.len()).unwrap();
        for x in self.vals.iter().rev() {
            write!(out, "{x:016x}").unwrap();
        }
        write!(out, " {:020x} ", self.seeds).unwrap();
        for w in self.rules.iter().rev() {
            write!(out, "{w:03x}").unwrap();
        }
        for a in &self.splits {
            write!(out, " {}", a.len()).unwrap();
            for &(x, y) in a {
                write!(out, " {x} {y}").unwrap();
            }
        }
        write!(out, " {}", self.roots.len()).unwrap();
        for &(x, y, z) in &self.roots {
            write!(out, " {x} {y} {z}").unwrap();
        }
    }
}
fn main() {
    let mut stats = [0usize; 7];
    let mut stream = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let board = Board::read(&line.unwrap());
        let large: Vec<_> = (1..10).filter(|&i| board.degree[i] >= 4).collect();
        stats[0] += 1;
        stats[1] += large.len();
        let mut out = large.len().to_string();
        for i in large {
            let pool = board.pool(i);
            stats[2] += pool.vals.len();
            stats[3] = stats[3].max(pool.vals.len());
            stats[4] += pool.rules.len();
            stats[5] += pool.splits.iter().map(Vec::len).sum::<usize>();
            stats[6] += pool.roots.len();
            pool.write(i, &mut out);
        }
        writeln!(stream, "{out}").unwrap();
    }
    stream.flush().unwrap();
    eprintln!(
        "matrices={} groups={} arms={} max_n={} rules={} productions={} roots={}",
        stats[0], stats[1], stats[2], stats[3], stats[4], stats[5], stats[6]
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_roots_and_productions_by_direct_sums() {
        let board = Board::read("000000002000000020000002000002000020003013042");
        let i = 9;
        let p = board.pool(i);
        let n = p.vals.len();
        assert_eq!(n, 261);
        assert!(p
            .vals
            .windows(2)
            .all(|q| (q[0] % 63, q[0]) < (q[1] % 63, q[1])));
        let mut roots = vec![];
        let mut parts = vec![vec![]; n];
        for a in 0..n {
            for b in 0..=a {
                let sum = p.vals[a] + p.vals[b];
                for c in 0..n {
                    if p.vals[c] == sum {
                        parts[c].push((a, b));
                    }
                    if c <= b && sum + p.vals[c] == board.rows[i] {
                        roots.push((a, b, c));
                    }
                }
            }
        }
        assert_eq!(roots.len(), 131);
        assert_eq!(roots, p.roots);
        assert_eq!(parts, p.splits);
        let mut line = String::new();
        p.write(i, &mut line);
        let mut it = line.split_whitespace();
        assert_eq!(it.next(), Some("9"));
        assert_eq!(it.next(), Some("261"));
        let lanes = it.next().unwrap();
        assert_eq!(lanes.len(), 16 * n);
        for (x, &v) in p.vals.iter().enumerate() {
            let pos = 16 * (n - 1 - x);
            assert_eq!(usize::from_str_radix(&lanes[pos..pos + 16], 16), Ok(v));
        }
        let tips = u128::from_str_radix(it.next().unwrap(), 16).unwrap();
        for j in 0..10 {
            if get(board.rows[i], j) != 0 {
                assert_eq!(p.vals[(tips >> (8 * j) & 255) as usize], 1 << (6 * j));
            }
        }
        let rules = it.next().unwrap();
        for (z, &rule) in p.rules.iter().enumerate() {
            let pos = 3 * (p.rules.len() - 1 - z);
            assert_eq!(usize::from_str_radix(&rules[pos..pos + 3], 16), Ok(rule));
        }
    }
}
