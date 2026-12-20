"""Untrusted hint pipeline for EXP-088. No external solver verdict is assumed by Lean."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys

import generate_arms
import generate_census
import generate_overlap
import generate_traces

ROOT = generate_census.ROOT
SRC = ROOT / "verification" / "generators" / "hints"
NATIVE = ("census_hints", "arm_hints", "overlap_pools", "overlap_trace")
TAPES = (
    "census.tape",
    "rows.txt",
    "arm.tape",
    "arm4740.txt",
    "pools.tape",
    "overlap_traces.txt",
)


def triangles(rows, arms, output):
    count = kept = rules = 0
    for row, arm in zip(rows, arms, strict=True):
        count += 1
        _, _, a, b = arm.split()
        for val in (a, b):
            size = int(val[-3:], 16) // 16
            rules += size * (size + 1) // 2
        if a == "0":
            if len(row.strip()) != 55 or not row.startswith("0" * 10) or b != "0":
                raise ValueError(f"Unexpected remaining matrix {count}")
            output.write(row[10:])
            kept += 1
    if (count, kept) != (99161, 4740):
        raise ValueError("Incorrect arm tape")
    return rules


def render(folder: Path, dest: Path):
    dest.mkdir(exist_ok=True, parents=True)

    def save(name, body):
        (dest / (name + ".lean")).write_bytes(body.encode())

    for name, body in generate_census.generate(
        (folder / TAPES[0]).read_text(encoding="ascii")
    ):
        save(name, body)

    def read(i):
        return (folder / TAPES[i]).open(encoding="ascii")

    generate_arms.PAGES = dest
    with read(2) as arms:
        for name, body in generate_arms.generate(arms):
            save(name, body)
    with read(2) as arms, read(4) as pools:
        for n, page in enumerate(generate_overlap.batches(arms, pools)):
            generate_overlap.write(dest, n, page)
    with read(2) as arms, read(4) as pools, read(5) as traces:
        for name, body in generate_traces.generate(arms, pools, traces):
            save(name, body)
    if len(list(dest.glob("Golay*.lean"))) != 209:
        raise ValueError("Unexpected proof packet count")


def produce(folder: Path):
    folder.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    revision = "20ddd01716a87c0fcf06ae4752d85a4abc15bcdf"
    if os.name == "nt":
        for channel in ("1.100.1", "stable"):
            native = Path.home()/".rustup"/"toolchains"/(channel+"-x86_64-pc-windows-gnu")/"bin"
            exe_path = native/"rustc.exe"
            if exe_path.is_file() and revision in subprocess.check_output(
                    [exe_path, "-vV"], encoding="ascii"):
                env["PATH"] = str(native) + os.pathsep + env["PATH"]
                break
    rustc = shutil.which("rustc", path=env["PATH"])
    if not rustc:
        raise RuntimeError("rustc required for hint regeneration")

    version = subprocess.check_output([rustc, "-vV"], env=env, encoding="ascii")
    print(version.strip(), flush=True)
    if "release: 1.100.1" not in version or revision not in version:
        raise RuntimeError("Install rustc 1.100.1")

    def exe(name):
        return folder / (name + (".exe" if os.name == "nt" else ""))

    for name in NATIVE:
        subprocess.run(
            [
                rustc,
                "--edition=2021",
                "-Dwarnings",
                "-O",
                "-Coverflow-checks=yes",
                SRC / (name + ".rs"),
                "-o",
                exe(name),
            ],
            env=env,
            check=True,
        )

    def pipe(name, dst, *args, src=None):
        command = [exe(name), *args]
        print("Generating", dst, flush=True)
        with (folder / dst).open("wb") as w:
            if src is None:
                subprocess.run(command, stdout=w, check=True)
            else:
                with (folder / src).open("rb") as r:
                    subprocess.run(command, stdin=r, stdout=w, check=True)

    c, r, a, m, p, t = TAPES
    pipe(NATIVE[0], c)
    pipe(NATIVE[0], r, "--rows")
    pipe(NATIVE[1], a, src=r)
    with (
        (folder / r).open(encoding="ascii") as rows,
        (folder / a).open(encoding="ascii") as arms,
        (folder / m).open("w", encoding="ascii", newline="\n") as out,
    ):
        rules = triangles(rows, arms, out)
    print("Arm rules", rules, flush=True)
    pipe(NATIVE[2], p, src=m)
    answer = subprocess.check_output(
        [exe(NATIVE[3]), folder / m, folder / p, folder / t], encoding="ascii"
    )
    print(answer, flush=True)
    return rules


def replay(folder):
    files = [folder / TAPES[i] for i in (3, 4, 5)]
    output = {}
    for name, inputs in [("check_pools", files[:2]), ("check_overlap_trace", files)]:
        result = subprocess.check_output(
            [sys.executable, "-I", "-B", SRC / (name + ".py"), *inputs], encoding="utf8"
        ).strip()
        print(result, flush=True)
        output[name] = result
    return output
