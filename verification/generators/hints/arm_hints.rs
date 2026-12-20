use std::io::{self, BufRead};
const LIMIT: [usize; 47] = [
    0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 8, 8, 9, 9, 10, 10,
    11, 12, 12, 13, 14, 15, 16, 16, 17, 18, 19, 20, 21, 22, 22, 23,
];
fn row(line: &str) -> [usize; 10] {
    let mut x = [0; 10];
    let mut it = line.chars();
    let start = if line.len() == 45 { 1 } else { 0 };
    for i in start..10 {
        for j in i..10 {
            let k = it.next().unwrap().to_digit(16).unwrap() as usize;
            x[i] += k << (6 * j);
            x[j] += k << (6 * i);
        }
    }
    x
}
const ONES: usize = ((1usize << 60) - 1) / 63;
const HIGH: usize = ONES * 32;
fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let a = row(&line);
        let d = a.map(|v| v % 63);
        let mut masks = [0; 1024];
        let mut ss = [0; 1024];
        let mut vv = [0; 1024];
        for m in 1usize..1024 {
            let i = m.trailing_zeros() as usize;
            let b = m & (m - 1);
            masks[m] = masks[b] | (63 << (6 * i));
            vv[m] = vv[b] + d[i];
            ss[m] = ss[b] + (masks[b] & a[i]) % 63 + ((a[i] >> (6 * i)) & 63) / 2;
        }
        let exempt = usize::from(
            d[0] >= 2
                && d.iter()
                    .map(|&k| match k {
                        2 => 3,
                        3 => 2,
                        _ => 0,
                    })
                    .sum::<usize>()
                    <= 17,
        );
        let mut bad = vec![];
        for i in 0..10 {
            let n = d[i];
            if n < 4 {
                continue;
            }
            let set = a[i];

            let mut bins = vec![vec![]; n + 1];
            let mut success = false;
            let mut tried = std::collections::HashMap::new();
            for j in 0..10 {
                if set & (63 << (6 * j)) != 0 {
                    bins[1].push(1usize << (6 * j));
                }
            }

            for s in 2..=n / 2 {
                if s * 2 > n && s < n - 1 {
                    continue;
                }
                let mut new = vec![];
                for l in 1..=s / 2 {
                    if s - l > n / 2 {
                        continue;
                    }
                    for &x in &bins[l] {
                        for &y in &bins[s - l] {
                            if 2 * l == s && x > y {
                                continue;
                            }

                            let q = x + y;
                            if ((set + HIGH - q) & HIGH) != HIGH {
                                continue;
                            }
                            if tried.insert(q, ()).is_some() {
                                continue;
                            }
                            let mut fail = false;
                            if 2 * s <= n {
                                for m in 0..1024 {
                                    if m >> i & 1 == 1 {
                                        continue;
                                    }
                                    if ss[m] + (q & masks[m]) % 63 > LIMIT[s + vv[m]]
                                        || ss[m] + ((set - q) & masks[m]) % 63
                                            > LIMIT[n - s + vv[m]]
                                    {
                                        fail = true;

                                        break;
                                    }
                                }
                            }
                            if !fail {
                                new.push(q);
                            }
                        }
                    }
                }
                bins[s] = new;
            }
            for l in 1..=n / 3 {
                for k in l..=(n - l) / 2 {
                    let r = n - l - k;
                    if r > n / 2 {
                        continue;
                    }
                    for &x in &bins[l] {
                        for &y in &bins[k] {
                            if l == k && x > y {
                                continue;
                            }

                            if ((set + HIGH - x - y) & HIGH) != HIGH {
                                continue;
                            }
                            if bins[r].contains(&(set - x - y)) {
                                success = true;
                            }
                        }
                    }
                }
            }
            if !success {
                let palette: Vec<usize> = bins.iter().flatten().copied().collect();
                bad.push((palette.len(), i, palette));
            }
        }
        bad.sort();
        let mat: String = a.iter().rev().map(|x| format!("{x:015x}")).collect();
        let deg = d.iter().rev().fold(0usize, |v, &x| v * 64 + x);
        if bad.len() <= exempt {
            println!("{deg} {mat} 0 0");
            continue;
        }
        let mut answer = [String::from("0"), String::from("0")];
        for (ix, (n, i, v)) in bad.into_iter().take(exempt + 1).enumerate() {
            let u = a[i];
            let mut tips = 0u128;
            for j in 0..10 {
                if u & (63 << (6 * j)) != 0 {
                    let t = v.iter().position(|&x| x == 1usize << (6 * j)).unwrap();
                    tips |= (t as u128) << (8 * j);
                }
            }
            assert!(n <= 255);
            let header = (tips << 12) | ((n as u128) << 4) | i as u128;
            let mut out = String::new();
            for x in (0..n).rev() {
                for y in (0..=x).rev() {
                    let q = v[x] + v[y];
                    let mut rule = 4096;
                    if let Some(j) =
                        (0..10).find(|&j| ((u >> (6 * j)) & 63) < ((q >> (6 * j)) & 63))
                    {
                        rule = 2048 + j;
                    } else if 2 * (q % 63) > d[i] {
                        rule = 0;
                    } else if let Some(j) = v.iter().position(|&z| z == q) {
                        rule = 2058 + j;
                    } else {
                        for w in 0..1024 {
                            if w >> i & 1 == 1 {
                                continue;
                            }
                            if ss[w] + (q & masks[w]) % 63 > LIMIT[vv[w] + q % 63] {
                                rule = w;
                                break;
                            }
                            if ss[w] + ((u - q) & masks[w]) % 63 > LIMIT[vv[w] + (u - q) % 63] {
                                rule = w + 1024;
                                break;
                            }
                        }
                    }
                    assert!(rule < 4096);
                    out.push_str(&format!("{:03x}", rule));
                }
            }
            for &x in v.iter().rev() {
                out.push_str(&format!("{:016x}", x));
            }
            out.push_str(&format!("{:023x}", header));
            answer[ix] = out;
        }
        println!("{deg} {mat} {} {}", answer[0], answer[1]);
    }
}
