"""Render closed arithmetic and implication proof terms, grouped by pool batch."""

import argparse
from pathlib import Path

from generate_census import NS, balanced
from generate_overlap import batches, encode


def traces(line):
    it = iter(line.split())

    def number():
        return int(next(it))

    j = number()
    proofs = []
    for _ in range(number()):
        labels = []
        headers = []
        data = offset = 0
        for _ in range(number()):
            label, mode, count = number(), number(), number()
            args = [int(next(it), 16) for _ in range(count)]
            bits = max((x.bit_length() for x in args), default=0)
            if bits >= 256 or count >= 1 << 20 or mode >= 4096:
                raise ValueError("overflow in trace header")
            labels.append(label)
            headers.append(mode + (bits << 12) + (count << 20) + (offset << 40))
            for x in args:
                data |= x << offset
                offset += bits
        proofs.append(
            f"⟨{len(labels)}, {encode(labels, 40)}, {encode(headers, 64)}, 0x{data:x}⟩"
        )
    if next(it, None) is not None:
        raise ValueError("trailing certificate")
    return j, proofs


def emit(row, line):
    i, d, p, _, _, _ = row
    name = f"block{i:04}"
    j, proof = traces(line)
    return (
        f"def {name}Steps : List Trace := [" + ",\n".join(proof) + "]\n"
        f"theorem {name}_trace : proofCheck {name} {d} 0x{p} {j} {name}Steps = true :="
        " by decide +kernel\n"
    )


def generate(arms, pools, tape):
    titles, imports = [], []
    for n, page in enumerate(batches(arms, pools)):
        module = f"GolayTrace{n:03}"
        imports.append("import Proof." + module)
        title = f"closed{n:03}"
        titles.append(title)
        out = [
            "import Proof.GolayOverlapSound",
            f"import Proof.GolayPool{n:03}",
            f"namespace {NS}",
            "set_option maxRecDepth 500000",
            "set_option maxHeartbeats 2000000000",
        ]
        for row in page:
            out.append(emit(row, next(tape)))
        out.append(
            f"def {title} : List Nat := [" + ",\n".join("0x" + a[2] for a in page) + "]"
        )
        out.append(f"theorem {title}_ok : Excluded {title} :=")
        for row in page:
            k = f"block{row[0]:04}"
            out.append(f"  excluded_cons (overlap_sound {k}_checked {k}_trace) (")
        out.extend(["  excluded_nil" + ")" * len(page), f"end {NS}", ""])
        yield module, "\n".join(out)
    if next(tape, None) is not None:
        raise ValueError("unexpected trailing graphs")
    all_rows = balanced(titles, lambda x, y: f"({x} ++ {y})")
    proof = balanced(
        [s + "_ok" for s in titles], lambda x, y: f"(excluded_join {x} {y})"
    )
    yield (
        "GolayTraceIndex",
        "\n".join(
            imports
            + [
                f"namespace {NS}",
                f"def discharged : List Nat := {all_rows}",
                f"theorem discharged_ok : Excluded discharged := {proof}",
                f"end {NS}",
                "",
            ]
        ),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("arms", "pools", "traces", "output"):
        parser.add_argument(name, type=Path)
    cfg = parser.parse_args()
    with (
        cfg.arms.open() as arms,
        cfg.pools.open() as pools,
        cfg.traces.open() as stream,
    ):
        for name, content in generate(arms, pools, stream):
            print(name, len(content))
            (cfg.output / (name + ".lean")).write_text(
                content, encoding="utf8", newline="\n"
            )


if __name__ == "__main__":
    main()
