"""Deterministically regenerate Lean input pages from census_hints stdout."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAGES = ROOT / "lean" / "Proof"
NS = "Phase2M.Coverage.Packed"


def balanced(names, join):
    if len(names) == 1:
        return names[0]
    m = len(names) // 2
    return join(balanced(names[:m], join), balanced(names[m:], join))


def bundle(names, title):
    body = balanced(names, lambda a, b: f"({a} ++ {b})")
    proof = balanced([v + "_ok" for v in names], lambda a, b: f"(combine {a} {b})")
    return (
        f"def {title} : Page := {body}\n"
        f"theorem {title}_ok : ready {title} = true := {proof}\n"
    )


def generate(text):
    records = []
    for line in text.splitlines():
        d, c, work, tape = line.split()
        int(tape, 16)
        records.append((int(d), int(c), int(work), tape))
    if (len(records), sum(r[1] for r in records)) != (5497, 99161):
        raise ValueError("unexpected census size")
    books = []
    pages = []
    entries = []
    cost = size = 0
    for d, c, work, tape in records:
        entries.append(f"  ⟨{d}, 0x{tape}, {c}⟩")
        cost += work
        size += work
        if cost >= 3800:
            pages.append(entries)
            cost, entries = 0, []
        if size >= 113000 and not entries:
            books.append(pages)
            size, pages = 0, []
    if entries:
        pages.append(entries)
    if pages:
        books.append(pages)
    titles, imports = [], []
    for i, pages in enumerate(books):
        title = f"batch{i:02}"
        titles.append(title)
        module = f"GolayCensusBatch{i:02}"
        imports.append(f"import Proof.{module}")
        out = [
            "import Proof.GolayCensusPages",
            f"namespace {NS}",
            "set_option maxRecDepth 500000",
            "set_option maxHeartbeats 1000000000",
        ]
        chunks = []
        for j, items in enumerate(pages):
            name = title + f"_{j:03}"
            chunks.append(name)
            out.extend(
                [
                    f"def {name} : Page := [",
                    ",\n".join(items) + "]",
                    f"theorem {name}_ok : ready {name} = true := by decide +kernel",
                ]
            )
        out.extend([bundle(chunks, title), f"end {NS}", ""])
        yield module, "\n".join(out)
    yield (
        "GolayCensusIndex",
        "\n".join(
            imports + [f"namespace {NS}", bundle(titles, "catalogue"), f"end {NS}", ""]
        ),
    )
