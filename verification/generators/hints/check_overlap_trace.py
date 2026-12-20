"""Replay EXP-088 overlap pools and negated claims from plain text.

The input consists of 45-hex-digit upper triangles, one complete pool
line and one proof line per triangle. This check uses coordinate tuples,
explicit subsets, direct arithmetic and previous claims. It does not call
the Rust search, its bit-parallel interval and convolution routines, or
Lean. The mathematical implication from real trees to the checked laws is
a separate obligation in the GolayOverlap* modules.
"""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import time

# Single and double split capacities, as in GolayRankCaps.lean.
ONE = (
    0,
    0,
    1,
    1,
    1,
    1,
    1,
    1,
    1,
    2,
    2,
    2,
    2,
    2,
    3,
    3,
    3,
    4,
    4,
    5,
    5,
    6,
    6,
    6,
    7,
    8,
    8,
    9,
    9,
    10,
    10,
    11,
    12,
    12,
    13,
    14,
    15,
    16,
    16,
    17,
    18,
    19,
    20,
    21,
    22,
    22,
    23,
)
TWO = (
    0,
    0,
    1,
    1,
    2,
    2,
    2,
    2,
    2,
    2,
    3,
    3,
    3,
    3,
    3,
    4,
    4,
    4,
    5,
    5,
    6,
    6,
    7,
    8,
    8,
    8,
    9,
    9,
    10,
    10,
    11,
    12,
    12,
    13,
    14,
    15,
    16,
    16,
    17,
    18,
    19,
    20,
    21,
    21,
    22,
    22,
    23,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unpack(raw):
    require(0 <= raw < 1 << 60, "invalid vector")
    return tuple((raw >> (6 * j)) & 63 for j in range(10))


class Check:
    def __init__(self, matrix):
        require(len(matrix) == 45, "need a nine-group triangle")
        self.mat = [[0] * 10 for _ in range(10)]
        entries = iter(matrix)
        for i in range(1, 10):
            for j in range(i, 10):
                val = int(next(entries), 16)
                self.mat[i][j] += val
                self.mat[j][i] += val
        self.degree = list(map(sum, self.mat))
        require(
            sum(self.degree) == 46 and all(2 <= d <= 25 for d in self.degree[1:]),
            "bad degree list",
        )
        self.bands = {}
        self.val = {}
        self.children = {}
        self.roots = {}

    def cut(self, w):
        if w not in self.bands:
            ids = [j for j in range(10) if w >> j & 1]
            volume = sum(self.degree[j] for j in ids)
            inside = sum(self.mat[i][j] for i in ids for j in ids) // 2
            self.bands[w] = ids, volume, inside
        return self.bands[w]

    def pools(self, tape, trace_only=False):
        it = iter(tape.split())
        groups = [i for i, n in enumerate(self.degree) if n >= 4]
        require(int(next(it)) == len(groups), "wrong number of groups")
        for i in groups:
            require(int(next(it)) == i, "group out of order")
            n, raw = int(next(it)), next(it)
            require(0 < n <= 1024 and len(raw) == 16 * n, "bad value lanes")
            seeds, rules = int(next(it), 16), next(it)
            require(len(rules) == 3 * n * (n + 1) // 2, "bad triangle length")
            words = [int(raw[(n - x - 1) * 16 : (n - x) * 16], 16) for x in range(n)]
            require(
                words == sorted(set(words), key=lambda y: (y % 63, y)), "pool order"
            )
            for x, word in enumerate(words):
                q = unpack(word)
                require(
                    1 <= sum(q) <= self.degree[i] // 2
                    and all(a <= b for a, b in zip(q, self.mat[i])),
                    "arm outside its row",
                )
                self.val[i, x] = q
                length = int(next(it))
                require(length >= 0, "negative branch count")
                self.children[i, x] = [
                    (int(next(it)), int(next(it))) for _ in range(length)
                ]
            nr = int(next(it))
            require(nr >= 0, "negative root count")
            self.roots[i] = [tuple(int(next(it)) for _ in range(3)) for _ in range(nr)]
            if not trace_only:
                self.cover(i, words, seeds, rules)
        require(next(it, None) is None, "trailing pool fields")

    def cover(self, i, words, seeds, rules):
        """Check all ordered alternatives up to arm exchange symmetry."""
        full = self.mat[i]
        size = self.degree[i]
        target = sum(v << (6 * j) for j, v in enumerate(full))
        index = {value: x for x, value in enumerate(words)}
        for j, count in enumerate(full):
            if count:
                require(
                    index.get(1 << (6 * j)) == seeds >> (8 * j) & 255,
                    "missing singleton",
                )
        roots = []
        children = [[] for _ in words]
        position = len(rules)
        # All sums and valid differences here are carry-free, by the row
        # bound and its size of at most 25. Recheck instruction inequalities
        # and support counts with the explicit coordinates whenever used.
        for x, a in enumerate(words):
            for y in range(x + 1):
                value = a + words[y]
                position -= 3
                rule = int(rules[position : position + 3], 16)
                if 2048 <= rule < 2058:
                    j = rule - 2048
                    require(
                        self.val[i, x][j] + self.val[i, y][j] > full[j],
                        "bad overflow rule",
                    )
                    continue
                q = unpack(value)
                require(all(z <= f for z, f in zip(q, full)), "uncertified overflow")
                other = index.get(target - value)
                if other is not None and y >= other:
                    roots.append((x, y, other))
                if 2 * sum(q) > size:
                    continue
                if rule < 2048:
                    w = rule % 1024
                    require(not (w >> i & 1), "one-cut parent on wrong side")
                    ids, volume, inside = self.cut(w)
                    part = q if rule < 1024 else [a - b for a, b in zip(full, q)]
                    require(
                        inside + sum(part[j] for j in ids) > ONE[volume + sum(part)],
                        "invalid one-cut certificate",
                    )
                    require(value not in index, "rejected vector still present")
                else:
                    require(index.get(value) == rule - 2058, "missing split parent")
                    children[rule - 2058].append((x, y))
        require(roots == self.roots[i], "incomplete root list")
        require(
            all(child == self.children[i, x] for x, child in enumerate(children)),
            "incomplete split list",
        )

    def arithmetic(self, role, i, x, j, y, t, w):
        q = self.val[i, x]
        r = self.val[(j if role == 3 else i), y]
        if role in (1, 2):
            if role == 2 and sum(q) <= sum(r):
                return True
            part = [a + b if role == 1 else a - b for a, b in zip(q, r)]
            other = [u - v for u, v in zip(self.mat[i], part)]
            if min(part + other) < 0:
                return True
            if min(sum(q), sum(r)) <= 1 or w >> i & 1:
                return False
            ids, vol, fixed = self.cut(w)
            return any(
                fixed + sum(z[j] for j in ids) > TWO[vol + sum(z)]
                for z in [part, other]
            )
        require(role == 3, "wrong direct claim")
        a, b, m = q[j], r[i], self.mat[i][j]
        if t > min(a, b, 25) or a + b > m + t:
            return True
        if min(sum(q), sum(r)) <= 1 or w >> i & 1 or w >> j & 1:
            return False
        ids, vol, fixed = self.cut(w)
        p2 = [u - v for u, v in zip(self.mat[i], q)]
        r2 = [u - v for u, v in zip(self.mat[j], r)]
        return any(
            fixed + sum(p[k] + s[k] for k in ids) + m0 > TWO[vol + sum(p) + sum(s)]
            for p, s, m0 in [
                (q, r, t),
                (q, r2, a - t),
                (p2, r, b - t),
                (p2, r2, m + t - a - b),
            ]
        )

    def expand(self, claim, mode, args, denied):
        role, i, x, j, y, t = claim
        if mode == 1025:
            if role == 1:
                x, y = y, x
            else:
                require(role == 3, "wrong reverse split")
                i, j, x, y = j, i, y, x
        if role == 2:
            x, y = y, x
        require(role < 4 and sum(self.val[i, x]) >= 2, "invalid expansion")
        for (a, b), v in zip(self.children[i, x], args, strict=True):
            if v & 65535:
                options = (
                    live(i, a),
                    live(i, b),
                    apart(i, a, b),
                    under(i, x, a),
                    under(i, x, b),
                )
                require(denied[v] in options, "invalid direct split dependency")
            elif role == 1:
                require(
                    denied[v >> 16] in (apart(i, a, y), apart(i, b, y)),
                    "bad disjoint split",
                )
            elif role == 2:
                require(
                    denied[v >> 16] in (under(i, y, a), under(i, y, b)),
                    "bad nested split",
                )
            else:
                require(role == 3, "bad live split")
                for s in range(t + 1):
                    options = (meet(i, a, j, y, s), meet(i, b, j, y, t - s))
                    require(denied[ref(v, s + 1)] in options, "missing overlap summand")

    def alternatives(self, claim, z, args, denied, g, case):
        role, i, x, _, _, _ = claim
        require(z in self.roots and role in (0, 4), "invalid center")
        for num, ((a, b, c), v) in enumerate(zip(self.roots[z], args, strict=True)):
            if z == g and num != case:
                require(v == 0, "unexpected argument for excluded root")
            elif v & 65535:
                options = (
                    live(z, a),
                    live(z, b),
                    live(z, c),
                    apart(z, a, b),
                    apart(z, a, c),
                    apart(z, b, c),
                )
                require(denied[v] in options, "invalid direct root dependency")
            elif i == z:
                require(role == 0, "wrong own-root claim")
                for idx, (l, r, s) in enumerate([(a, b, c), (b, c, a), (c, a, b)], 1):
                    options = [apart(i, x, r), apart(i, x, s)]
                    if l != x:
                        options.append(under(i, l, x))
                    require(
                        denied[ref(v, idx)] in options, "missing root placement denial"
                    )
            else:
                require(role == 0, "wrong cross-root claim")
                n = self.val[i, x][z]
                for s in range(n + 1):
                    for r in range(n + 1 - s):
                        idx = 1 + s * (n + 1) - s * (s - 1) // 2 + r
                        options = (
                            meet(i, x, z, a, s),
                            meet(i, x, z, b, r),
                            meet(i, x, z, c, n - r - s),
                        )
                        require(
                            denied[ref(v, idx)] in options, "missing three-way summand"
                        )

    def replay(self, trace, counts):
        it = iter(trace.split())
        group, cases = int(next(it)), int(next(it))
        expected = 1 if group == 10 else len(self.roots[group])
        require(cases == expected and cases > 0, "wrong number of proofs")
        for case in range(cases):
            denied = [None]
            size = int(next(it))
            require(0 < size < 65536, "invalid proof size")
            for step in range(1, size + 1):
                code, w, length = int(next(it)), int(next(it)), int(next(it))
                require(
                    0 <= code < 1 << 40 and w >= 0 and length >= 0, "invalid record"
                )
                args = [int(next(it), 16) for _ in range(length)]
                require(all(v >= 0 for v in args), "negative dependency")
                claim = (
                    code & 15,
                    code >> 4 & 15,
                    code >> 8 & 1023,
                    code >> 18 & 15,
                    code >> 22 & 1023,
                    code >> 32,
                )
                role, i, x, j, y, t = claim
                require(
                    role <= 4 and (role == 4) == (step == size),
                    "missing or early conclusion",
                )
                if role == 4:
                    require(code == 4, "noncanonical conclusion")
                elif role != 3:
                    require(j == t == 0 and (role > 0 or y == 0), "unused claim fields")
                else:
                    require(i != j, "self-overlap")
                if w < 1024:
                    require(
                        not args and self.arithmetic(*claim, w), "failed arithmetic"
                    )
                elif w in (1024, 1025):
                    self.expand(claim, w, args, denied)
                else:
                    self.alternatives(claim, w - 1030, args, denied, group, case)
                denied.append(normalize(*claim))
                counts[role] += 1
        require(next(it, None) is None, "trailing proof fields")
        return cases


def ref(word, index):
    return word >> (16 * index) & 65535


def normalize(role, i, x, j=0, y=0, t=0):
    if role == 1 and x < y:
        x, y = y, x
    if role == 3 and i < j:
        i, j, x, y = j, i, y, x
    return role, i, x, j, y, t


def live(i, x):
    return normalize(0, i, x)


def apart(i, x, y):
    return normalize(1, i, x, 0, y)


def under(i, x, y):
    return normalize(2, i, x, 0, y)


def meet(i, x, j, y, count):
    return normalize(3, i, x, j, y, count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("triangles", "pools", "proofs"):
        parser.add_argument(name, type=Path)
    parser.add_argument(
        "--trace-only",
        action="store_true",
        help="assume the supplied pools and replay only the denials",
    )
    args = parser.parse_args()
    start = time.perf_counter()
    counts = Counter()
    rows = proofs = 0
    with (
        args.triangles.open(encoding="ascii") as source,
        args.pools.open(encoding="ascii") as pools,
        args.proofs.open(encoding="ascii") as traces,
    ):
        for rows, (triangle, palette, trace) in enumerate(
            zip(source, pools, traces, strict=True), 1
        ):
            try:
                item = Check(triangle.strip())
                item.pools(palette, args.trace_only)
                proofs += item.replay(trace, counts)
            except (ValueError, KeyError, IndexError, StopIteration) as exc:
                raise ValueError(f"matrix {rows} rejected: {exc}") from exc
    require(rows > 0, "empty input")
    print(
        f"rows={rows} proofs={proofs} roles={dict(sorted(counts.items()))} "
        f"steps={sum(counts.values())} pools_checked={not args.trace_only} "
        f"seconds={time.perf_counter() - start:.6f}"
    )


if __name__ == "__main__":
    main()
