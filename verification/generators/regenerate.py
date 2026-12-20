"""Recompute the finite exclusion, the auxiliary star table and the earlier certificate."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parents[1]
sys.path.insert(0, str(TOOLS.parent))
sys.path.insert(0, str(TOOLS))
import census_hints as hints
import obtain


def digest(path):
    with path.open("rb") as f:
        from hashlib import file_digest
        return file_digest(f, "sha256").hexdigest()


def generate(work):
    work.mkdir(parents=True, exist_ok=False)
    dest = work/"generated"
    dest.mkdir()
    if not __debug__:
        raise ValueError("Run without optimization")
    print(sys.version, flush=True)
    generator = ROOT/obtain.GEN
    if digest(generator) != obtain.GEN_SHA:
        raise ValueError("Generator digest mismatch")
    reuse = subprocess.check_output([sys.executable, "-I", "-B", "-X", "utf8", generator],
                                    cwd=work).replace(b"\r\n", b"\n")
    earlier = ROOT/"lean/lower37/Certificate.lean"
    if reuse != earlier.read_bytes():
        raise ValueError("Kuprel certificate mismatch")
    print("PASS lower37/Certificate.lean", digest(earlier), flush=True)
    subprocess.run([sys.executable, "-I", "-B", TOOLS/"gen_heptad_tables.py", work], check=True)
    name = "GolayHeptadTables.lean"
    if (work/name).read_bytes() != (ROOT/"lean"/"Proof"/name).read_bytes():
        raise ValueError("Heptad table mismatch")
    (ROOT/"lean"/"Proof"/name).write_bytes((work/name).read_bytes())
    print("PASS", name, digest(work/name), flush=True)
    hints.produce(work)
    tapes = json.loads((ROOT/"certificates/tapes.json").read_bytes())
    if set(tapes) != set(hints.TAPES):
        raise ValueError("Unexpected tape set")
    for key, expected in sorted(tapes.items()):
        if digest(work/key) != expected:
            raise ValueError("Tape mismatch: "+key)
        print("PASS", key, expected, flush=True)
    from ast import literal_eval
    caps = (ROOT/"lean/Proof/GolayRankCaps.lean").read_text(encoding="utf8")
    table = literal_eval(caps.split("def limits : List (List Nat) := ", 1)[1].split("def limit", 1)[0].strip())
    def floor(m):
        return m if m <= 6 else m-1 if m <= 10 else 9 if m == 11 else 10 if m <= 15 else 11
    checks = 0
    for z in range(4):
        for l in range(24):
            for i in range(l+1):
                checks += 1
                if (i <= table[z][i+l]) != (floor(l)+floor(23-i) <= 11+z+l-i):
                    raise ValueError("Rank cap mismatch", z, i, l)
    split = []
    counts = []
    with (work/"overlap_traces.txt").open(encoding="ascii") as f:
        for row, s in enumerate(f, 1):
            slot, number = map(int, s.split(maxsplit=2)[:2])
            counts.append(number)
            if number != 1:
                split.append((row, slot, number))
    if (len(counts), sum(counts), split) != (4740, 4742, [(4589, 2, 3)]):
        raise ValueError("Unexpected trace partition")
    print("PASS", checks, "cap comparisons, one split (row, slot, roots)", split, flush=True)
    hints.render(work, dest)
    modules = json.loads((ROOT/"verification/modules.json").read_bytes())
    expected = {k: v["sha256"] for k,v in modules.items() if v["source"] == "forest"}
    produced = {"Proof/"+p.name: digest(p) for p in dest.iterdir()}
    if len(expected) != 209 or produced != expected:
        raise ValueError("Certificate mismatch", produced.items() ^ expected.items())
    for key in expected:
        if (dest/Path(key).name).read_bytes() != (ROOT/"lean"/key).read_bytes():
            raise ValueError("Source mismatch: "+key)
        (ROOT/"lean"/key).write_bytes((dest/Path(key).name).read_bytes())
    print("PASS all 209 generated modules byte for byte", flush=True)
    hints.replay(work)
    print("REGENERATION PASS", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("new_directory", type=Path)
    generate(parser.parse_args().new_directory.resolve())
