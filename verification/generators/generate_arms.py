"""Rebuild arm certificates in the temporary source directory of a Lean audit.

Inputs are untrusted. Each generated module must prove exact ordered
equality to a page of the kernel census, the pointwise validation of
each elimination, and exact equality to an explicit residual list.
"""

import argparse
from pathlib import Path
import re

from generate_census import NS, PAGES, balanced

PREAMBLE = f"""import Proof.GolayArmBook
namespace {NS}
set_option maxRecDepth 500000
set_option maxHeartbeats 1000000000
"""


def join(a, b):
    return f"({a} ++ {b})"


def proof(operation, names):
    return balanced([x + "_ok" for x in names], lambda a, b: f"({operation} {a} {b})")


def page(name, entries):
    groups, terms, code = [], [], []
    work = 0

    def flush():
        nonlocal work
        idx = f"{name}_{len(groups)}"
        groups.append(idx)
        code.extend(
            [
                f"def {idx} : List Item := [",
                ",\n".join(terms) + "]",
                f"theorem {idx}_ok : {idx}.all certified = true := by decide +kernel",
            ]
        )
        terms.clear()
        work = 0

    saved = []
    for d, p, b, c in entries:
        if b == "0":
            saved.append("0x" + p)
        terms.append(f"  ⟨{d},0x{p},0x{b},0x{c}⟩")
        work += 7
        for val in (b, c):
            n = int(val[-3:], 16) // 16
            work += n * (n + 1) // 2
        if work > 4200 or len(terms) >= 100:
            flush()
    if terms or not groups:
        flush()
    code.extend(
        [
            f"def {name} : List Item := {balanced(groups, join)}",
            f"theorem {name}_ok : {name}.all certified = true := {proof('concatCheck', groups)}",
            f"def {name}Left : List Nat := [" + ",\n".join(saved) + "]",
            f"theorem {name}Left_ok : Extends (listRows {name.replace('arm', 'batch')}) {name}Left :=",
            f"  reduceBook {name}_ok (by decide +kernel) (by decide +kernel)",
        ]
    )
    return code


def aggregate(name, old, names):
    return [
        f"def {name} : List Nat := {balanced(names, join)}",
        f"theorem {name}_ok : Extends (listRows {old}) {name} := {proof('joinBook', names)}",
    ]


def generate(tape):
    imports, titles = [], []
    for path in sorted(PAGES.glob("GolayCensusBatch*.lean")):
        idx = path.stem[-2:]
        module = "GolayArmBatch" + idx
        imports.append("import Proof." + module)
        code, names = [PREAMBLE], []
        for chunk in path.read_text(encoding="utf8").split(" : Page := [")[1:]:
            name = f"arm{idx}_{len(names):03}"
            entries = []
            for degree, size in re.findall(r"⟨(\d+), 0x[0-9a-f]+, (\d+)⟩", chunk):
                for _ in range(int(size)):
                    record = next(tape).split()
                    if record[0] != degree or len(record) != 4:
                        raise ValueError("ordered degree mismatch")
                    entries.append(record)
            code.extend(page(name, entries))
            names.append(name + "Left")
        title = "left" + idx
        titles.append(title)
        code.extend(aggregate(title, "batch" + idx, names))
        code.extend([f"end {NS}", ""])
        yield module, "\n".join(code)
    if next(tape, None) is not None:
        raise ValueError("trailing tape")
    out = imports + [f"namespace {NS}", "set_option maxRecDepth 60000"]
    out.extend(aggregate("remaining", "catalogue", titles))
    out.extend(
        [
            "theorem residual_count : remaining.length = 4740 := by decide +kernel",
            f"end {NS}",
            "",
        ]
    )
    yield "GolayArmIndex", "\n".join(out)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("tape", type=Path)
    args.add_argument("output", type=Path)
    cfg = args.parse_args()
    with cfg.tape.open(encoding="utf8") as stream:
        for name, body in generate(stream):
            print(name, len(body))
            (cfg.output / (name + ".lean")).write_text(
                body, encoding="utf8", newline="\n"
            )


if __name__ == "__main__":
    main()
