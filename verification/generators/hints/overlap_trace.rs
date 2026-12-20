//! Residual certificate generator. Reads the EXP-088 nine-group triangles
//! and the complete corresponding tape from overlap_pools.rs. The Lean
//! checker must validate both tapes. No conclusion relies on Rust accepting
//! an arithmetic inequality or recording a deletion correctly.
use std::collections::HashMap;
use std::env;
use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::time::Instant;

type Pair = (usize, usize);
type Root = (usize, usize, usize);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Claim {
    Live(usize),
    Apart(usize, usize),
    Under(usize, usize),
    Meet(usize, usize, usize),
    Void,
}
use Claim::*;
impl Claim {
    fn canonical(self) -> Self {
        match self {
            Apart(x, y) if x < y => Apart(y, x),
            Meet(x, y, t) if x < y => Meet(y, x, t),
            _ => self,
        }
    }
}
fn uint(it: &mut std::str::SplitAsciiWhitespace) -> usize {
    it.next().unwrap().parse().unwrap()
}
fn get(x: usize, j: usize) -> usize {
    x >> (6 * j) & 63
}
fn convolve(mut a: u32, b: u32) -> u32 {
    let mut val = 0;
    while a != 0 {
        val |= b << a.trailing_zeros();
        a &= a - 1;
    }
    val
}
fn mask(lo: usize, hi: usize) -> u32 {
    if hi < lo {
        0
    } else {
        (2u32 << hi) - (1u32 << lo)
    }
}
const CAP: [usize; 47] = [
    0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11,
    12, 12, 13, 14, 15, 16, 16, 17, 18, 19, 20, 21, 21, 22, 22, 23,
];
struct Board {
    rows: [usize; 10],
    mask: [usize; 1024],
    volume: [usize; 1024],
    inside: [usize; 1024],
    // Global dense numbering internally. All proof identifiers are local.
    nodes: Vec<(usize, usize)>,
    local: Vec<usize>,
    groups: Vec<usize>,
    children: Vec<Vec<Pair>>,
    roots: [Vec<Root>; 10],
}
impl Board {
    fn read(line: &str, tape: &str) -> Self {
        assert_eq!(line.len(), 45);
        let mut s = Self {
            rows: [0; 10],
            mask: [0; 1024],
            volume: [0; 1024],
            inside: [0; 1024],
            nodes: vec![],
            local: vec![],
            groups: vec![],
            children: vec![],
            roots: std::array::from_fn(|_| vec![]),
        };
        let mut digits = line.chars();
        for i in 1..10 {
            for j in i..10 {
                let t = digits.next().unwrap().to_digit(16).unwrap() as usize;
                s.rows[i] += t << (6 * j);
                s.rows[j] += t << (6 * i);
            }
        }
        for w in 1usize..1024 {
            let i = w.trailing_zeros() as usize;
            let prev = w & (w - 1);
            s.mask[w] = s.mask[prev] | (63 << (6 * i));
            s.volume[w] = s.volume[prev] + s.rows[i] % 63;
            s.inside[w] = s.inside[prev] + (s.rows[i] & s.mask[prev]) % 63 + get(s.rows[i], i) / 2;
        }
        assert_eq!(s.volume[1023], 46);
        let mut it = tape.split_ascii_whitespace();
        s.groups = (1..10).filter(|&i| s.rows[i] % 63 >= 4).collect();
        assert_eq!(uint(&mut it), s.groups.len());
        assert!(!s.groups.is_empty());
        for &i in &s.groups {
            assert_eq!(uint(&mut it), i);
            let n = uint(&mut it);
            assert!((1..=1024).contains(&n));
            let vals = it.next().unwrap();
            assert_eq!(vals.len(), 16 * n);
            let base = s.nodes.len();
            let mut previous = (0, 0);
            for x in 0..n {
                let pos = (n - x - 1) * 16;
                let val = usize::from_str_radix(&vals[pos..pos + 16], 16).unwrap();
                assert!((0..10).all(|j| get(val, j) <= get(s.rows[i], j)));
                assert!(previous < (val % 63, val));
                previous = (val % 63, val);
                s.nodes.push((i, val));
                s.local.push(x);
            }
            // The seed map and triangular merge proofs are consumed by Lean.
            assert_eq!(it.next().unwrap().len(), 20);
            assert_eq!(it.next().unwrap().len(), 3 * n * (n + 1) / 2);
            for x in base..base + n {
                let mut opts: Vec<Pair> = vec![];
                for _ in 0..uint(&mut it) {
                    let y = base + uint(&mut it);
                    let z = base + uint(&mut it);
                    assert!(z <= y && y < x);
                    assert_eq!(s.nodes[y].1 + s.nodes[z].1, s.nodes[x].1);
                    assert!(opts.last().is_none_or(|&p| p < (y, z)));
                    opts.push((y, z));
                }
                s.children.push(opts);
            }
            for _ in 0..uint(&mut it) {
                let x = base + uint(&mut it);
                let y = base + uint(&mut it);
                let z = base + uint(&mut it);
                assert!(z <= y && y <= x && x < base + n);
                assert_eq!(s.nodes[x].1 + s.nodes[y].1 + s.nodes[z].1, s.rows[i]);
                assert!(s.roots[i].last().is_none_or(|&p| p < (x, y, z)));
                s.roots[i].push((x, y, z));
            }
        }
        assert!(it.next().is_none());
        s
    }
    fn packed(&self, c: Claim) -> u64 {
        let (role, a, b, t) = match c {
            Void => return 4,
            Live(x) => (0, x, None, 0),
            Apart(x, y) => (1, x, Some(y), 0),
            Under(x, y) => (2, x, Some(y), 0),
            Meet(x, y, t) => (3, x, Some(y), t),
        };
        let i = self.nodes[a].0;
        let x = self.local[a];
        let (j, y) = b.map_or((0, 0), |b| {
            (if role == 3 { self.nodes[b].0 } else { 0 }, self.local[b])
        });
        (role | (i << 4) | (x << 8) | (j << 18) | (y << 22) | (t << 32)) as u64
    }
    fn own_bad(&self, x: usize, y: usize, nested: bool) -> Option<usize> {
        let (i, q) = self.nodes[x];
        let (j, r) = self.nodes[y];
        assert_eq!(i, j);
        let full = self.rows[i];
        let part = if nested {
            if q % 63 <= r % 63 || (0..10).any(|k| get(q, k) < get(r, k)) {
                return Some(0);
            }
            q - r
        } else {
            if (0..10).any(|k| get(q, k) + get(r, k) > get(full, k)) {
                return Some(0);
            }
            q + r
        };
        if q % 63 <= 1 || r % 63 <= 1 {
            return None;
        }
        let rem = 1022 ^ (1 << i);
        let mut w = rem;
        loop {
            for z in [part, full - part] {
                if self.inside[w] + (z & self.mask[w]) % 63 > CAP[self.volume[w] + z % 63] {
                    return Some(w);
                }
            }
            if w == 0 {
                return None;
            }
            w = (w - 1) & rem;
        }
    }
    // If requested, keep a separating cut for one particular count.
    fn cross(&self, x: usize, y: usize, track: u32) -> (u32, usize) {
        let (i, q) = self.nodes[x];
        let (j, r) = self.nodes[y];
        assert_ne!(i, j);
        let a = get(q, j);
        let b = get(r, i);
        let m = get(self.rows[i], j);
        let mut allowed = mask((a + b).saturating_sub(m), a.min(b));
        if allowed == 0 || track != 0 && allowed & track == 0 || q % 63 < 2 || r % 63 < 2 {
            return (allowed, 0);
        }
        let rem = 1022 ^ (1 << i) ^ (1 << j);
        let mut w = rem;
        let q2 = self.rows[i] - q;
        let r2 = self.rows[j] - r;
        loop {
            let bound = |u: usize, v: usize| {
                let g = self.inside[w] + (u & self.mask[w]) % 63 + (v & self.mask[w]) % 63;
                CAP[self.volume[w] + u % 63 + v % 63] as i32 - g as i32
            };
            let lo = (a as i32 - bound(q, r2))
                .max(b as i32 - bound(q2, r))
                .max(0);
            let hi = bound(q, r).min(bound(q2, r2) + (a + b) as i32 - m as i32);
            if lo > hi {
                return (0, w);
            }
            allowed &= mask(lo as usize, hi as usize);
            if allowed == 0 || w == 0 || track != 0 && allowed & track == 0 {
                return (allowed, w);
            }
            w = (w - 1) & rem;
        }
    }
    fn arithmetic(&self, c: Claim) -> usize {
        match c {
            Apart(x, y) => self.own_bad(x, y, false).unwrap(),
            Under(x, y) => self.own_bad(x, y, true).unwrap(),
            Meet(x, y, t) => {
                if t > 25 {
                    return 0;
                }
                let (bit, w) = self.cross(x, y, 1 << t);
                assert_eq!(bit >> t & 1, 0);
                w
            }
            _ => panic!("No arithmetic rule for {c:?}"),
        }
    }
}
#[derive(Clone)]
struct Active {
    live: Vec<bool>,
    apart: Vec<Vec<bool>>,
    under: Vec<Vec<bool>>,
    meet: Vec<Vec<u32>>,
}
impl Active {
    fn create(b: &Board) -> Self {
        let n = b.nodes.len();
        let mut s = Self {
            live: vec![true; n],
            apart: vec![vec![false; n]; n],
            under: vec![vec![false; n]; n],
            meet: vec![vec![0; n]; n],
        };
        for x in 0..n {
            for y in 0..=x {
                if b.nodes[x].0 == b.nodes[y].0 {
                    s.apart[x][y] = b.own_bad(x, y, false).is_none();
                    s.apart[y][x] = s.apart[x][y];
                    s.under[x][y] = b.own_bad(x, y, true).is_none();
                } else {
                    s.meet[x][y] = b.cross(x, y, 0).0;
                    s.meet[y][x] = s.meet[x][y];
                }
            }
        }
        s
    }
    fn holds(&self, c: Claim) -> bool {
        match c {
            Live(x) => self.live[x],
            Apart(x, y) => self.apart[x][y],
            Under(x, y) => self.under[x][y],
            Meet(x, y, t) => t <= 25 && self.meet[x][y] >> t & 1 != 0,
            Void => false,
        }
    }
}

// Recursively reconstruct antecedents using the original untrimmed alternatives.
// Stamp 0 refers to arithmetic. A derived deletion may refer only to an earlier
// stamp, so even ties inside a sweep cannot give circular dependencies.
#[derive(Default)]
struct History {
    times: HashMap<Claim, (usize, usize)>,
}
impl History {
    fn drop_claim(&mut self, c: Claim, mode: usize) {
        let previous = self
            .times
            .insert(c.canonical(), (self.times.len() + 1, mode));
        assert!(previous.is_none());
    }
}
fn sweep(b: &Board, a: &mut Active, history: &mut History, choice: Option<(usize, usize)>) -> bool {
    let n = b.nodes.len();
    let mut kids = b.children.clone();
    let mut roots = b.roots.clone();
    if let Some((g, id)) = choice {
        roots[g] = vec![roots[g][id]];
    }
    loop {
        let old = history.times.len();
        for x in 0..n {
            if !a.live[x] || b.nodes[x].1 % 63 <= 1 {
                continue;
            }
            kids[x].retain(|&(y, z)| {
                a.live[y] && a.live[z] && a.apart[y][z] && a.under[x][y] && a.under[x][z]
            });
            if kids[x].is_empty() {
                a.live[x] = false;
                history.drop_claim(Live(x), 1024);
                continue;
            }
            for y in 0..n {
                if !a.live[y] {
                    continue;
                }
                if b.nodes[x].0 == b.nodes[y].0 {
                    if a.apart[x][y]
                        && !kids[x].iter().any(|&(l, r)| a.apart[l][y] && a.apart[r][y])
                    {
                        a.apart[x][y] = false;
                        a.apart[y][x] = false;
                        history.drop_claim(Apart(x, y), if x >= y { 1024 } else { 1025 });
                    }
                    if a.under[y][x]
                        && !kids[x].iter().any(|&(l, r)| a.under[y][l] && a.under[y][r])
                    {
                        a.under[y][x] = false;
                        history.drop_claim(Under(y, x), 1024);
                    }
                } else if a.meet[x][y] != 0 {
                    let mut gone = a.meet[x][y];
                    for &(l, r) in &kids[x] {
                        gone &= !convolve(a.meet[l][y], a.meet[r][y]);
                        if gone == 0 {
                            break;
                        }
                    }
                    a.meet[x][y] &= !gone;
                    a.meet[y][x] = a.meet[x][y];
                    while gone != 0 {
                        history.drop_claim(
                            Meet(x, y, gone.trailing_zeros() as usize),
                            if x >= y { 1024 } else { 1025 },
                        );
                        gone &= gone - 1;
                    }
                }
            }
        }
        for &j in &b.groups {
            roots[j].retain(|&(x, y, z)| {
                a.live[x]
                    && a.live[y]
                    && a.live[z]
                    && a.apart[x][y]
                    && a.apart[y][z]
                    && a.apart[z][x]
            });
            if roots[j].is_empty() {
                history.drop_claim(Void, 1030 + j);
                return true;
            }
        }
        for x in (0..n).rev() {
            if !a.live[x] {
                continue;
            }
            let (i, v) = b.nodes[x];
            for &j in &b.groups {
                let fits = if i == j {
                    roots[j].iter().any(|&(l, r, s)| {
                        let along = |p: usize, q: usize, t: usize| {
                            (p == x || a.under[p][x]) && a.apart[x][q] && a.apart[x][t]
                        };
                        along(l, r, s) || along(r, s, l) || along(s, l, r)
                    })
                } else {
                    roots[j].iter().any(|&(l, r, s)| {
                        convolve(convolve(a.meet[x][l], a.meet[x][r]), a.meet[x][s]) >> (get(v, j))
                            & 1
                            != 0
                    })
                };
                if !fits {
                    history.drop_claim(Live(x), 1030 + j);
                    a.live[x] = false;
                    break;
                }
            }
        }
        if history.times.len() == old {
            return false;
        }
    }
}

struct Step {
    claim: u64,
    mode: usize,
    args: Vec<String>,
}
struct Trace<'a> {
    board: &'a Board,
    final_state: &'a Active,
    history: &'a History,
    choice: Option<(usize, usize)>,
    index: HashMap<Claim, u16>,
    steps: Vec<Step>,
}
impl<'a> Trace<'a> {
    fn new(
        board: &'a Board,
        final_state: &'a Active,
        history: &'a History,
        choice: Option<(usize, usize)>,
    ) -> Self {
        Self {
            board,
            final_state,
            history,
            choice,
            index: HashMap::new(),
            steps: vec![],
        }
    }
    fn pick(&self, stamp: usize, options: &[Claim]) -> Option<Claim> {
        options
            .iter()
            .copied()
            .map(Claim::canonical)
            .filter(|&c| !self.final_state.holds(c))
            .filter_map(|c| {
                let prev = self.history.times.get(&c).map_or(0, |s| s.0);
                (prev < stamp).then_some((c, (!self.index.contains_key(&c), prev)))
            })
            .min_by_key(|s| s.1)
            .map(|s| s.0)
    }
    fn packed_list(&mut self, stamp: usize, groups: &[Vec<Claim>]) -> String {
        let mut refs = vec![];
        for g in groups {
            let c = self
                .pick(stamp, g)
                .unwrap_or_else(|| panic!("missing prior denial at {stamp} for {g:?}"));
            refs.push(self.derive(c));
        }
        let mut s = String::new();
        while let Some(k) = refs.pop() {
            if s.is_empty() {
                write!(s, "{k:x}").unwrap();
            } else {
                write!(s, "{k:04x}").unwrap();
            }
        }
        s.push_str("0000");
        s
    }
    fn expand(&mut self, stamp: usize, claim: Claim, mode: usize) -> Vec<String> {
        let (x, y) = match claim {
            Live(x) => (x, x),
            Under(y, x) => (x, y),
            Apart(a, b) | Meet(a, b, _) => {
                if mode == 1024 {
                    (a, b)
                } else {
                    (b, a)
                }
            }
            Void => unreachable!(),
        };
        assert!(self.board.nodes[x].1 % 63 >= 2);
        let mut args = vec![];
        for &(b, c) in &self.board.children[x] {
            if let Some(q) = self.pick(
                stamp,
                &[Live(b), Live(c), Apart(b, c), Under(x, b), Under(x, c)],
            ) {
                args.push(format!("{:x}", self.derive(q)));
                continue;
            }
            let list = match claim {
                Apart(..) => vec![vec![Apart(b, y), Apart(c, y)]],
                Under(..) => vec![vec![Under(y, b), Under(y, c)]],
                Meet(_, _, t) => (0..=t)
                    .map(|s| vec![Meet(b, y, s), Meet(c, y, t - s)])
                    .collect(),
                _ => panic!("surviving production for {claim:?}"),
            };
            args.push(self.packed_list(stamp, &list));
        }
        args
    }
    fn centers(&mut self, stamp: usize, claim: Claim, j: usize) -> Vec<String> {
        let mut args = vec![];
        for (idx, &(b, c, e)) in self.board.roots[j].iter().enumerate() {
            if self.choice.is_some_and(|(g, t)| g == j && t != idx) {
                args.push("0".to_string());
                continue;
            }
            if let Some(q) = self.pick(
                stamp,
                &[
                    Live(b),
                    Live(c),
                    Live(e),
                    Apart(b, c),
                    Apart(b, e),
                    Apart(c, e),
                ],
            ) {
                args.push(format!("{:x}", self.derive(q)));
                continue;
            }
            let Live(x) = claim else {
                panic!("surviving root for void");
            };
            let mut list = vec![];
            if self.board.nodes[x].0 == j {
                for (p, q, r) in [(b, c, e), (c, e, b), (e, b, c)] {
                    let mut forbidden = vec![Apart(x, q), Apart(x, r)];
                    if x != p {
                        forbidden.push(Under(p, x));
                    }
                    list.push(forbidden);
                }
            } else {
                let n = get(self.board.nodes[x].1, j);
                for r in 0..=n {
                    for s in 0..=n - r {
                        list.push(vec![Meet(x, b, r), Meet(x, c, s), Meet(x, e, n - r - s)]);
                    }
                }
            }
            args.push(self.packed_list(stamp, &list));
        }
        args
    }
    fn derive(&mut self, c: Claim) -> u16 {
        let c = c.canonical();
        if let Some(&i) = self.index.get(&c) {
            return i;
        }
        assert!(!self.final_state.holds(c));
        let (mode, args) = if let Some(&(stamp, mode)) = self.history.times.get(&c) {
            let args = if mode < 1030 {
                self.expand(stamp, c, mode)
            } else {
                self.centers(stamp, c, mode - 1030)
            };
            (mode, args)
        } else {
            (self.board.arithmetic(c), vec![])
        };
        self.steps.push(Step {
            claim: self.board.packed(c),
            mode,
            args,
        });
        let id = u16::try_from(self.steps.len()).unwrap();
        assert!(self.index.insert(c, id).is_none());
        id
    }
}

fn prove(b: &Board, init: &Active, choice: Option<(usize, usize)>) -> Option<Vec<Step>> {
    let mut final_state = init.clone();
    let mut history = History::default();
    if !sweep(b, &mut final_state, &mut history, choice) {
        return None;
    }
    let mut trace = Trace::new(b, &final_state, &history, choice);
    trace.derive(Void);
    Some(trace.steps)
}
fn solve(b: &Board) -> Option<(usize, Vec<Vec<Step>>)> {
    let init = Active::create(b);
    if let Some(proof) = prove(b, &init, None) {
        return Some((10, vec![proof]));
    }
    let mut choices = b.groups.clone();
    choices.sort_by_key(|&g| b.roots[g].len());
    for group in choices {
        let mut proofs = vec![];
        for idx in 0..b.roots[group].len() {
            if let Some(proof) = prove(b, &init, Some((group, idx))) {
                proofs.push(proof);
            } else {
                break;
            }
        }
        if proofs.len() == b.roots[group].len() {
            return Some((group, proofs));
        }
    }
    None
}
#[derive(Default)]
struct Totals {
    matrices: usize,
    open: usize,
    split: usize,
    proofs: usize,
    steps: usize,
    max: usize,
    args: usize,
    hex: usize,
    max_arg: usize,
    types: [usize; 5],
}
fn main() {
    let mut args = env::args().skip(1);
    let source = BufReader::new(File::open(args.next().unwrap()).unwrap());
    let mut pools = BufReader::new(File::open(args.next().unwrap()).unwrap()).lines();
    let mut output = BufWriter::new(File::create(args.next().unwrap()).unwrap());
    let stop = args
        .next()
        .map_or(usize::MAX, |x| x.parse::<usize>().unwrap());
    let begin = Instant::now();
    let mut t = Totals::default();
    for (idx, line) in source.lines().take(stop).enumerate() {
        let line = line.unwrap();
        let tape = pools.next().unwrap().unwrap();
        let board = Board::read(&line, &tape);
        t.matrices += 1;
        if let Some((group, proofs)) = solve(&board) {
            if group != 10 {
                t.split += 1;
                eprintln!(
                    "split line {} group {} branches {}",
                    idx + 1,
                    group,
                    proofs.len()
                );
            }
            write!(output, "{} {}", group, proofs.len()).unwrap();
            for proof in proofs {
                t.proofs += 1;
                t.steps += proof.len();
                t.max = t.max.max(proof.len());
                write!(output, " {}", proof.len()).unwrap();
                for step in proof {
                    t.types[step.claim as usize & 15] += 1;
                    t.args += step.args.len();
                    write!(output, " {} {} {}", step.claim, step.mode, step.args.len()).unwrap();
                    for a in step.args {
                        t.hex += a.len();
                        t.max_arg = t.max_arg.max(a.len());
                        write!(output, " {a}").unwrap();
                    }
                }
            }
            writeln!(output).unwrap();
        } else {
            t.open += 1;
            writeln!(output, "10 0").unwrap();
            eprintln!("open line {} {line}", idx + 1);
        }
        if t.matrices % 250 == 0 || t.matrices == 10 {
            eprintln!(
                "{} matrices {} open {} steps {} max {} args {} hex {:.3}s",
                t.matrices,
                t.open,
                t.steps,
                t.max,
                t.args,
                t.hex,
                begin.elapsed().as_secs_f64()
            );
            output.flush().unwrap();
        }
    }
    output.flush().unwrap();
    if t.matrices < stop {
        assert!(pools.next().is_none());
    }
    println!("matrices={} open={} splits={} proofs={} steps={} largest={} args={} hex={} max_arg={} roles={:?} seconds={:.6}",
   t.matrices,t.open,t.split,t.proofs,t.steps,t.max,t.args,t.hex,t.max_arg,t.types,begin.elapsed().as_secs_f64());
    assert_eq!(t.open, 0);
}
