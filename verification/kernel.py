"""Strict clean build. Each file must be in the import closure and hash ledger."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
END = "Proof/GolayCensusConclusion.lean"
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]
TOOLCHAIN = "leanprover/lean4:v4.37.0-rc2"
BAN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|extern|run_cmd|run_tac|initialize|IO)\b")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tool(name):
    exe = name + (".exe" if os.name == "nt" else "")
    folder = TOOLCHAIN.replace("/", "--").replace(":", "---")
    for binary in (Path.home()/".elan"/"toolchains"/folder/"bin"/exe,
                   Path(shutil.which(exe) or exe).absolute()):
        if binary.is_file():
            return str(binary)
    raise RuntimeError(f"Install {TOOLCHAIN} with elan or put its binaries on PATH")


def lean_env(work):
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith(("LEAN", "LAKE"))}
    env.update(LEAN_PATH=str(work), LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=TOOLCHAIN)
    return env


def run(cmd, work, env):
    r = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
    if r.returncode:
        raise RuntimeError(f"{Path(cmd[0]).name} {cmd[1:]} failed ({r.returncode})\n{r.stdout}")
    return r.stdout


def inputs(root=ROOT):
    ledger = json.loads((root/"verification/modules.json").read_bytes())
    if (root/"verification/lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("Toolchain mismatch")
    folder = root/"lean"
    sources, deps = {}, {}
    for path in sorted(folder.rglob("*.lean")):
        n = path.relative_to(folder).as_posix()
        raw = path.read_bytes()
        if sha(raw) != ledger[n]["sha256"]:
            raise ValueError(f"Source mismatch: {n}")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", raw.decode("utf8"), flags=re.S)
        match = BAN.search(code)
        if match:
            raise ValueError(f"Forbidden term in {n}: {match[0]}")
        sources[n] = raw
        deps[n] = {m.replace(".", "/")+".lean" for m in re.findall(
            r"^\s*import\s+([A-Za-z0-9_.]+)", code, re.M) if m != "Std"}
    needed = set()
    def descend(n):
        if n in needed:
            return
        needed.add(n)
        for child in deps[n]:
            descend(child)
    descend(END)
    if set(sources) != needed or set(ledger) != needed or len(needed) != 363:
        raise ValueError("Unexpected module closure")
    return sources, deps


def build(work, jobs):
    start = time.perf_counter()
    raw, deps = inputs()
    work.mkdir(parents=True, exist_ok=False)
    lean = tool("lean")
    env = lean_env(work)
    version = run([lean, "--version"], work, env).strip()
    if not version.startswith("Lean (version 4.37.0-rc2,"):
        raise RuntimeError(version)
    print(version, flush=True)
    print("Clean source tree", len(raw), "modules", platform.system(), platform.machine(),
          "workers", jobs, "flags", *FLAGS, flush=True)
    for name, data in raw.items():
        target = work/name
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data)

    def one(n):
        t = time.perf_counter()
        output = run([lean, *FLAGS, "-o", n[:-5]+".olean", n], work, env)
        if output.strip():
            print(output, flush=True)
        if not (work/n).with_suffix(".olean").is_file():
            raise RuntimeError(n)
        return time.perf_counter()-t

    running, done = {}, set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while deps or running:
            ready = sorted((n for n, needs in deps.items() if needs <= done),
                           key=lambda n: (-len(raw[n]), n))
            for n in ready[:jobs-len(running)]:
                del deps[n]
                running[pool.submit(one, n)] = n
            if not running:
                raise ValueError("Import cycle")
            for task in wait(running, return_when=FIRST_COMPLETED).done:
                n = running.pop(task)
                seconds = task.result()
                done.add(n)
                print(f"PASS {len(done):03}/{len(raw)} {n} {sha(raw[n])} {seconds:.3f}s",
                      flush=True)
    if inputs()[0] != raw or any((work/n).read_bytes() != b for n,b in raw.items()):
        raise ValueError("Input changed during verification")
    print(f"CLEAN BUILD PASS {len(done)} files {time.perf_counter()-start:.3f}s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--jobs", type=int, default=5)
    opt = parser.parse_args()
    if opt.jobs < 1:
        parser.error("workers must be positive")
    build(opt.work.resolve(), opt.jobs)
