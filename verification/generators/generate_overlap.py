"""Build reproducible input modules for the second cut pass."""

import argparse
from pathlib import Path

from generate_census import NS


def encode(values, width):
    if not all(0 <= x < 1 << width for x in values):
        raise ValueError("field overflow")
    return "0x%x" % sum(x << (i * width) for i, x in enumerate(values))


def parse_row(line):
    seq = iter(line.split())

    def read():
        return int(next(seq))

    def item(length):
        return sum(read() << (10 * i) for i in range(length))

    size = 0
    cells = ["blankPool"] * 10
    high = 0
    for _ in range(read()):
        slot, n = read(), read()
        v, seeds, rules = (next(seq) for _ in range(3))
        if cells[slot] != "blankPool" or n > 1024:
            raise ValueError("bad slot")
        offsets, pairs = [0], []
        for _ in range(n):
            pairs.extend(item(2) for _ in range(read()))
            offsets.append(len(pairs))
        roots = [item(3) for _ in range(read())]
        size += n * (n + 1) // 2
        high = max(high, n)
        cells[slot] = (
            f"getPool {n} 0x{v} 0x{seeds} 0x{rules} {encode(offsets, 20)}"
            f" {encode(pairs, 20)} {len(roots)} {encode(roots, 30)}"
        )
    if next(seq, None) is not None:
        raise ValueError("trailing words")
    return size, high, cells


def rows(arms, pools):
    it = (r.split() for r in arms if r.split()[2] == "0")
    for idx, (meta, line) in enumerate(zip(it, pools, strict=True)):
        d, p, _, _ = meta
        size, high, cells = parse_row(line)
        yield idx, int(d), p, size, high, cells


def one(entry):
    idx, d, p, _, _, cells = entry
    k = f"block{idx:04}"
    return (
        f"def {k} : Library := library [\n  " + ",\n  ".join(cells) + "]\n"
        f"theorem {k}_checked : libraryCheck {k} {d} 0x{p} = true := by decide +kernel\n"
    )


HEAD = f"""import Proof.GolayOverlapData
namespace {NS}
set_option maxRecDepth 500000
set_option maxHeartbeats 2000000000
"""


def batches(arms, pools):
    entries, cost = [], 0
    for row in rows(arms, pools):
        entries.append(row)
        cost += row[3]
        if cost >= 96000:
            yield entries
            entries, cost = [], 0
    if entries:
        yield entries


def write(output, number, page):
    name = f"GolayPool{number:03}"
    content = HEAD + "".join(one(row) for row in page) + f"end {NS}\n"
    if number < 2:
        content = "import Proof.GolayOverlapFast\n" + content.replace(
            ":= by decide +kernel", ":= fastLibrary_ok (by decide +kernel)"
        )
    (output / (name + ".lean")).write_text(content, encoding="utf-8", newline="\n")
    return name


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("arms", type=Path)
    ap.add_argument("pools", type=Path)
    ap.add_argument("output", type=Path)
    cfg = ap.parse_args()
    with (
        cfg.arms.open(encoding="utf8") as arms,
        cfg.pools.open(encoding="utf8") as pools,
    ):
        for n, page in enumerate(batches(arms, pools)):
            module = write(cfg.output, n, page)
            print(
                module,
                page[0][0],
                page[-1][0],
                sum(x[3] for x in page),
                max(x[4] for x in page),
            )


if __name__ == "__main__":
    main()
