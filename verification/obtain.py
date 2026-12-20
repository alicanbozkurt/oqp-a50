"""Materialize only pinned upstream modules. Never extract archive paths."""
from pathlib import Path
import hashlib
import json
import re
import shutil
import tempfile
from urllib.request import Request, urlopen
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PIN = "f20f6764e3a299194ce650d8b66b70e0c51f4710"
ARCHIVE = "https://codeload.github.com/Kuprel/oqm-a50/zip/"+PIN
LIMIT = 96 << 20
GEN = Path("verification/generators/upstream/kuprel_certificate.py")
GEN_SHA = "5343b129b412a4355af8297c2b2050a6de94f1eaf22171a43a8d3ac4639aecc7"


def fetch(dest):
    req = Request(ARCHIVE, headers={"User-Agent": "golay38-reproduction/1.0"})
    with urlopen(req, timeout=120) as response, dest.open("xb") as f:
        while chunk := response.read(1 << 20):
            if f.tell()+len(chunk) > LIMIT:
                raise ValueError("Archive exceeds size limit")
            f.write(chunk)


def port(data):
    data = data.replace(b"if_true", b"ite_true").replace(b"if_false", b"ite_false")
    data = re.sub(rb"\bif_neg\b", b"ite_eq_right", data)
    return re.sub(rb"\bif_pos\b", b"ite_eq_left", data)


def unbundle(archive, dest, wanted):
    if archive.stat().st_size > LIMIT or len(wanted) != 43:
        raise ValueError("Bad dependency inputs")
    with zipfile.ZipFile(archive) as z:
        script = z.getinfo("oqm-a50-"+PIN+"/lower37/certificate.py")
        if script.file_size > 1 << 20:
            raise ValueError("Oversize generator")
        generator = z.read(script)
        if hashlib.sha256(generator).hexdigest() != GEN_SHA:
            raise ValueError("Unrecognized upstream generator")
        (dest/GEN).parent.mkdir(parents=True, exist_ok=True)
        with (dest/GEN).open("xb") as f:
            f.write(generator)
        for name, info in sorted(wanted.items()):
            member = z.getinfo("oqm-a50-"+PIN+"/"+name)
            if member.file_size > 32 << 20:
                raise ValueError("Oversize entry")
            raw = z.read(member)
            if hashlib.sha256(raw).hexdigest() != info["upstream_sha256"]:
                raise ValueError("Upstream source mismatch: "+name)
            result = port(raw)
            if hashlib.sha256(result).hexdigest() != info["sha256"]:
                raise ValueError("Port mismatch: "+name)
            path = dest/"lean"/name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as f:
                f.write(result)
    print("UPSTREAM PASS 43 raw and 43 ported digests", PIN, flush=True)


def stage(dest, archive=None):
    """Restore the exact Lean import layout in a new, temporary source tree."""
    modules = json.loads((ROOT/"verification/modules.json").read_bytes())
    upstream = {k:v for k,v in modules.items() if v["source"]=="Kuprel"}
    artifacts = {k:v for k,v in modules.items() if v["source"] in {"forest","stars"}}
    ordinary = {k:v for k,v in modules.items() if "file" in v}
    if (len(ordinary),len(artifacts),len(upstream)) != (110,210,43):
        raise ValueError("Unexpected partition of sources")
    dest.mkdir(parents=True, exist_ok=False)
    shutil.copytree(ROOT/"verification", dest/"verification",
                    ignore=shutil.ignore_patterns("evidence", "__pycache__"))
    (dest/"certificates").mkdir()
    shutil.copy2(ROOT/"certificates/tapes.json", dest/"certificates/tapes.json")

    def install(key, data):
        if hashlib.sha256(data).hexdigest() != modules[key]["sha256"]:
            raise ValueError("Changed input: "+key)
        path = dest/"lean"/key
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as f:
            f.write(data)

    for key, info in ordinary.items():
        install(key, (ROOT/info["file"]).read_bytes())
    with zipfile.ZipFile(ROOT/"certificates/finite.zip") as z:
        if sorted(z.namelist()) != sorted(artifacts):
            raise ValueError("Unexpected certificate inventory")
        for name in sorted(artifacts):
            if z.getinfo(name).file_size > 32 << 20:
                raise ValueError("Oversized certificate")
            install(name, z.read(name))
    private = ROOT/"certificates/upstream.zip"
    if private.is_file():
        if archive is not None:
            raise ValueError("This offline edition already includes the upstream archive")
        archive = private
        print("Offline review edition", flush=True)
    if archive is None:
        archive = dest.parent/"kuprel.zip"
        fetch(archive)
    unbundle(archive, dest, upstream)
    print("Restored 110 proof sources and 210 generated certificate modules", flush=True)
