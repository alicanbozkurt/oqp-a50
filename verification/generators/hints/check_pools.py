"""Audit the local overlap pools independently of the Rust generator.

Read an ASCII file of nine-group matrices and the corresponding pool
tape. Verify the numerical requirements of the one-cut merge rules and
the complete split and root lists. This is a data audit, separate from
the Lean proof of soundness.
"""

from __future__ import annotations

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from itertools import zip_longest
import json
from pathlib import Path
import time


def require(condition, message):
    if not condition:
        raise ValueError(message)


def limits():
    source = Path(__file__).resolve().parents[3] / "lean/Proof/GolayRankCaps.lean"
    text = source.read_text(encoding="utf-8")
    body = text.split("def limits : List (List Nat) := ", 1)[1].split("def limit", 1)[0]
    table = literal_eval(body.strip())
    require(len(table) == 4 and len(table[1]) == 47, "Invalid Lean capacity table")
    return table[1]


def matrix(line):
    require(len(line) == 45, "Expected a 45-digit upper triangle")
    digits = iter(int(s, 16) for s in line)
    a = [[0] * 10 for _ in range(10)]
    for i in range(1, 10):
        for j in range(i, 10):
            v = next(digits)
            a[i][j] += v
            a[j][i] += v
    require(sum(map(sum, a)) == 46, "Degree sum differs from 46")
    require(all(2 <= sum(row) <= 25 for row in a[1:]), "Invalid degree")
    return a


def audit_row(line, packed, cap, counts):
    a = matrix(line)
    degree = list(map(sum, a))
    fields = iter(packed.split())
    indices = [i for i, v in enumerate(degree) if v >= 4]
    require(int(next(fields)) == len(indices), "Wrong number of groups")
    subsets = {}
    for i in indices:
        require(int(next(fields)) == i, "Wrong slot order")
        counts["groups"] += 1
        u = sum(c << (6 * j) for j, c in enumerate(a[i]))
        d = degree[i]
        n = int(next(fields))
        words, seeds_hex, rules = next(fields), next(fields), next(fields)
        require(0 < n <= 2038, "Invalid pool size")
        require(len(words) == 16 * n, "Bad vector packing")
        require(len(seeds_hex) == 20, "Bad seed packing")
        require(len(rules) == 3 * n * (n + 1) // 2, "Bad rule packing")
        require(
            all(c in "0123456789abcdefABCDEF" for c in words + seeds_hex + rules),
            "Non-hexadecimal pool data",
        )
        seeds = int(seeds_hex, 16)
        vals = [int(words[k : k + 16], 16) for k in range(0, len(words), 16)][::-1]
        require(vals == sorted(set(vals), key=lambda v: (v % 63, v)), "Wrong IDs")
        counts["values"] += n
        counts["max_n"] = max(n, counts["max_n"])
        index = {v: z for z, v in enumerate(vals)}
        for v in vals:
            require(v < 1 << 60 and 0 < 2 * (v % 63) <= d, "Out-of-range arm")
            require(
                all((v >> (6 * j) & 63) <= c for j, c in enumerate(a[i])),
                "Arm exceeds a slot digit",
            )
        for j, c in enumerate(a[i]):
            if c:
                require(vals[seeds >> (8 * j) & 255] == 1 << (6 * j), "Missing seed")
        parts = [[] for _ in vals]
        roots = []
        for x, v in enumerate(vals):
            for y, z in enumerate(vals[: x + 1]):
                off = len(rules) - 3 * (x * (x + 1) // 2 + y + 1)
                w = int(rules[off : off + 3], 16)
                q = v + z
                merge = index.get(q)
                if merge is not None:
                    parts[merge].append((x, y))
                other = index.get(u - q)
                if other is not None and y >= other:
                    roots.append((x, y, other))
                if 2048 <= w < 2058:
                    j = w - 2048
                    require((q >> (6 * j) & 63) > a[i][j], "Invalid digit witness")
                    counts["digit"] += 1
                    continue
                require(
                    all((q >> (6 * j) & 63) <= c for j, c in enumerate(a[i])),
                    "Missing digit violation",
                )
                if 2 * (q % 63) > d:
                    require(w == 0, "Unexpected large-sum rule")
                    counts["large"] += 1
                elif merge is not None:
                    require(w == merge + 2058, "Wrong merge ID")
                    counts["listed"] += 1
                else:
                    require(w < 2048, "Merge points outside the pool")
                    key = w % 1024
                    require(not key >> i & 1, "Cut includes its own group")
                    if key not in subsets:
                        sites = [h for h in range(10) if key >> h & 1]
                        subsets[key] = (
                            sum(degree[h] for h in sites),
                            sum(a[b][c] for b in sites for c in sites) // 2,
                            sum(63 << (6 * h) for h in sites),
                        )
                    cost, internal, mask = subsets[key]
                    side = q if w < 1024 else u - q
                    require(
                        internal + (mask & side) % 63 > cap[cost + side % 63],
                        "Unjustified rejected merge",
                    )
                    counts["cut"] += 1
        for expected in parts:
            require(int(next(fields)) == len(expected), "Wrong number of productions")
            actual = [(int(next(fields)), int(next(fields))) for _ in expected]
            require(actual == expected, "Wrong production list or order")
        require(int(next(fields)) == len(roots), "Wrong number of roots")
        actual = [tuple(int(next(fields)) for _ in range(3)) for _ in roots]
        require(actual == roots, "Wrong root list or order")
        counts["roots"] += len(roots)
    require(next(fields, None) is None, "Trailing data")


def audit(matrix_file: Path, tape: Path):
    cap = limits()
    counts = Counter()
    with (
        matrix_file.open(encoding="ascii") as matrices,
        tape.open(encoding="ascii") as pools,
    ):
        for pos, (line, packed) in enumerate(zip_longest(matrices, pools), 1):
            require(
                line is not None and packed is not None, f"Line count mismatch at {pos}"
            )
            try:
                audit_row(line.strip(), packed, cap, counts)
            except (ValueError, IndexError, StopIteration, RuntimeError) as exc:
                raise ValueError(f"Invalid pool tape on line {pos}: {exc}") from exc
            counts["matrices"] += 1
    require(counts["matrices"] > 0, "Empty matrix file")
    counts["rules"] = sum(counts[k] for k in ("digit", "large", "cut", "listed"))
    return dict(counts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("matrices", type=Path)
    parser.add_argument("tape", type=Path)
    args = parser.parse_args()
    start = time.monotonic()
    result = audit(args.matrices, args.tape)
    print(
        json.dumps(
            {**result, "seconds": round(time.monotonic() - start, 3)}, sort_keys=True
        )
    )
