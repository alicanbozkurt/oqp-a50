"""Replay every local module with the separately invoked stock leanchecker."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kernel


def replay(work, jobs, stream=None):
    sources, _ = kernel.inputs()
    env = kernel.lean_env(work)
    checker = kernel.tool("leanchecker")
    running, done, pending = {}, set(), set(sources)
    started = time.perf_counter()

    def check(n):
        start = time.perf_counter()
        mod = n[:-5].replace("/", ".")
        src = work/n
        if src.read_bytes() != sources[n] or not src.with_suffix(".olean").is_file():
            raise RuntimeError(n)
        out = kernel.run([checker, "--verbose", mod], work, env)
        if out.strip() != "replaying "+mod:
            raise RuntimeError(f"Unexpected leanchecker output for {n}: {out}")
        return time.perf_counter()-start, out.strip()

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            if stream is None:
                available = pending
            else:
                text = stream.read_text(encoding="utf8", errors="replace")
                if "Traceback (" in text:
                    raise RuntimeError("Upstream build failed")
                available = set(re.findall(r"^PASS \d+/363 ([^ ]+\.lean) ", text, re.M)) & pending
                if not available and not running and "CLEAN BUILD PASS" in text and pending:
                    raise RuntimeError(f"Missing build record: {pending}")
            ready = sorted(available, key=lambda n: (-len(sources[n]), n))
            for n in ready[:jobs-len(running)]:
                pending.remove(n)
                running[pool.submit(check, n)] = n
            if not running:
                time.sleep(2)
                continue
            for t in wait(running, return_when=FIRST_COMPLETED, timeout=4).done:
                name = running.pop(t)
                secs, line = t.result()
                done.add(name)
                print(f"PASS {len(done):03}/{len(sources)} {line} {secs:.3f}s", flush=True)
    if done != sources.keys():
        raise RuntimeError("Incomplete module coverage")
    print(f"REPLAY PASS {len(done)} files {time.perf_counter()-started:.3f}s", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("--jobs", type=int, default=5)
    ap.add_argument("--stream", type=Path, help="log of a currently running clean build")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("jobs must be positive")
    replay(args.work.resolve(), args.jobs, args.stream)
