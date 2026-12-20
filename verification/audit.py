"""Type checks, adversarial controls, axiom whitelist and proof graph inspection."""
from pathlib import Path
import argparse
from collections import deque
import hashlib
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kernel

HERE = kernel.ROOT/"verification/audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COV = "Phase2M.Coverage."
PACK = COV+"Packed."
DIRECT = "Golay.circuit_ge38"
MINC = "Golay.circuit_minimum_ge38"
SIZE = "Golay.Tensor.minimum_size53"
SIGNED = "Golay.Tensor.signed_network_size53"
FALSE = COV+"search9_17_eq_false"


def readback(out):
    names = (HERE/"declarations.txt").read_text(encoding="utf8").splitlines()
    entries = re.findall(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out)
    if [n for n, _ in entries] != names or len(set(names)) != len(names):
        raise ValueError("Incomplete or duplicated axiom readback")
    for name, body in entries:
        axes = {a.strip() for a in body.split(",") if a.strip()}
        if not axes <= ALLOWED:
            raise ValueError(f"Unexpected axioms for {name}: {axes}")
    print("AXIOMS PASS", len(names), "declarations", flush=True)


def dependencies(out):
    modules, edges, axes = {}, {}, set()
    count = None
    for row in out.strip().splitlines():
        mod, key, *refs = row.split("\t")
        if mod == "AXIOM":
            axes.add(key)
        elif mod == "VISITED":
            count = int(key)
        else:
            if key in edges:
                raise ValueError("Duplicate declaration "+key)
            modules[key] = mod
            edges[key] = refs
    if axes != ALLOWED or count is None or not len(edges) <= count:
        raise ValueError("Bad dependency audit", sorted(axes), count)
    if {x for refs in edges.values() for x in refs} - set(edges):
        raise ValueError("Incomplete dependency graph")

    def paths(start, required, excluded=()):
        pred = {start: None}
        todo = deque([start])
        while todo:
            name = todo.popleft()
            for child in edges[name]:
                if child not in pred:
                    todo.append(child)
                    pred[child] = name
        print(f"{start} reaches {len(pred)} project declarations in "
              f"{len({modules[n] for n in pred})} modules")
        for end in required:
            if end not in pred:
                raise ValueError(f"Missing dependency {start} -> {end}")
            chain = []
            while end is not None:
                chain.append(end)
                end = pred[end]
            print(" -> ".join(reversed(chain)))
        for end in excluded:
            if end in pred:
                raise ValueError(f"Unexpected dependency {start} -> {end}")
            print("Absent from", start, end)
        return {modules[n] for n in pred}

    print("Visited", count, "kernel constants including standard dependencies")
    print("Reached axioms", ", ".join(sorted(axes)))
    paths(DIRECT, [FALSE, COV+"direct_case37", "A50.count_lower", "Bound.represent",
                   COV+"route_to_rank"], [MINC, SIZE, "Golay.circuit_to_minimum_core"])
    paths(MINC, [FALSE, SIZE, "Golay.circuit_to_minimum_core", "Golay.Tensor.circuit_network",
                 COV+"general_branch"], [DIRECT])
    paths(SIZE, [FALSE, "Golay.Tensor.minimum_size", "Golay.Tensor.Minimum.order28_impossible",
                 "Golay.NetworkCapacity.realized", "Bound.Check.impossible"], [DIRECT])
    paths(SIGNED, [SIZE, "A50.Five.correct"], [DIRECT])
    mods = paths(FALSE, [PACK+k for k in ("final_step", "census_iff", "arm_sound",
                 "overlap_sound", "discharge_order", "discharged_ok", "walk_cover")],
                 [DIRECT, MINC])
    data = {n[:-5].replace("/", ".") for n,v in
            json.loads((kernel.ROOT/"verification/modules.json").read_bytes()).items()
            if v["source"] == "forest"}
    if len(data) != 209 or data-mods:
        raise ValueError("Data modules outside the proof", sorted(data-mods))
    print("DEPENDENCIES PASS all 209 data modules reached by", FALSE)


def audit(work, logs):
    work = work.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    env = kernel.lean_env(work)
    if not (work/kernel.END).with_suffix(".olean").is_file():
        raise FileNotFoundError("Build the conclusion first")
    for test, check, target in [("Statements", readback, "axioms.txt"),
                               ("Dependencies", dependencies, "dependencies.tsv")]:
        cmd = [kernel.tool("lean"), *kernel.FLAGS, str(HERE/(test+".lean"))]
        out = kernel.run(cmd, work, env)
        (logs/target).write_bytes(out.encode("utf8"))
        print(test, hashlib.sha256(out.encode("utf8")).hexdigest(), flush=True)
        check(out)
    print("PASS exact circuit costs, network bounds, exclusion, four negative controls")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("logs", type=Path)
    args = ap.parse_args()
    audit(args.work, args.logs)
