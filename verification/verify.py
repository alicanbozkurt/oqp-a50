"""Run the complete isolated verification with the standard library."""
import argparse
from hashlib import file_digest
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def integrity():
    records = {}
    for record in (ROOT/"SHA256SUMS").read_text(encoding="utf8").splitlines():
        value, name = record.split("  ", 1)
        if name in records:
            raise ValueError("Duplicate digest: "+name)
        records[name] = value
    files = {}
    for p in ROOT.rglob("*"):
        name = p.relative_to(ROOT)
        if name.parts[0] == ".git" or name.as_posix() == "SHA256SUMS":
            continue
        if p.is_symlink():
            raise ValueError("Symbolic link in package")
        if p.is_file():
            with p.open("rb") as f:
                files[name.as_posix()] = file_digest(f, "sha256").hexdigest()
    if files != records:
        raise ValueError("Package manifest mismatch", files.items() ^ records.items())
    print("SHA256 PASS", len(files), "files", flush=True)


def run(source, log, cmd):
    start = time.monotonic()
    print("Starting", log.name, flush=True)
    with log.open("xb") as output:
        process = subprocess.Popen([sys.executable, "-I", "-B", *cmd], cwd=source,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for raw in process.stdout:
            output.write(raw)
            output.flush()
            print(raw.decode("utf8", "replace").rstrip(), flush=True)
        if process.wait():
            raise RuntimeError("Verification failed in "+log.name)
    print("Finished", log.name, f"{time.monotonic()-start:.1f}s", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=5)
    p.add_argument("--kuprel-zip", type=Path, help="use an existing pinned GitHub zip")
    p.add_argument("--logs", type=Path, help="new directory outside this checkout")
    p.add_argument("--preflight", action="store_true", help="check sources only, no theorem verification")
    opt = p.parse_args()
    if opt.jobs < 1:
        p.error("Specify a positive worker count")
    if opt.logs and opt.logs.resolve().is_relative_to(ROOT):
        p.error("Save logs outside the immutable source tree")
    if not sys.flags.isolated or not sys.dont_write_bytecode:
        p.error("Run ./verify.sh")
    integrity()
    sys.path.insert(0, str(ROOT/"verification"))
    import kernel
    import obtain
    with tempfile.TemporaryDirectory(prefix="g38-") as base:
        base = Path(base).resolve()
        if base.is_relative_to(ROOT):
            raise ValueError("Set the system temporary directory outside the source tree")
        source = base/"package"
        obtain.stage(source, opt.kuprel_zip)
        raw, _ = kernel.inputs(source)
        lean = kernel.tool("lean")
        checker = kernel.tool("leanchecker")
        env = kernel.lean_env(source)
        version = kernel.run([lean, "--version"], source, env).strip()
        if "97c12b4b3a30da846df0acb6ea9bedffa21428ea" not in version:
            raise ValueError("Wrong Lean revision: "+version)
        if Path(lean).parent != Path(checker).parent:
            raise ValueError("Use leanchecker from the same toolchain")
        print("SOURCE CLOSURE PASS", len(raw), "modules", version, flush=True)
        if opt.preflight:
            print("Source preflight only. No proof was checked in this run.")
            return
        logs = (opt.logs or base/"logs").resolve()
        logs.mkdir(exist_ok=False, parents=True)
        work = base/"clean"
        jobs = str(opt.jobs)
        run(source, logs/"generation.txt", ["verification/generators/regenerate.py", base/"generated"])
        if kernel.inputs(source)[0] != raw:
            raise ValueError("Regenerated proof modules differ from committed data")
        run(source, logs/"build.txt", ["verification/kernel.py", work, "--jobs", jobs])
        run(source, logs/"audit.txt", ["verification/audit.py", work, logs])
        run(source, logs/"replay.txt", ["verification/replay.py", work, "--jobs", jobs])
    integrity()
    print("VERIFIED both 38-CNOT theorems, minimum size 53, searchAt 9 17 = false")


if __name__ == "__main__":
    main()
