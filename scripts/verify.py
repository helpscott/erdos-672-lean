#!/usr/bin/env python3
"""Rebuild the arithmetic proof in an isolated directory using only Lean and mathlib."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS", "LEAN_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[name] = "1"

import argparse
import collections
import concurrent.futures as cf
import hashlib
import heapq
from pathlib import Path
import re
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\-«»]+)", re.M)


def require(cond, reason):
    if not cond:
        raise RuntimeError(reason)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, choices=(1, 2, 3, 4))
    opts = parser.parse_args()
    os.chdir(ROOT)
    if os.name == "posix" and os.nice(0) < 10:
        os.nice(10 - os.nice(0))
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version)
    require("11acb17ec6b07a8f9e9173e6845197929540936b" in version,
            "Select the Lean version pinned in lean-toolchain.")
    paths = []
    for line in (ROOT / "sources.sha256").read_text(encoding="utf-8").splitlines():
        h, filename = line.split("  ", 1)
        f = Path(filename)
        require(not f.is_absolute() and ".." not in f.parts, str(f))
        require(hashlib.sha256(f.read_bytes()).hexdigest() == h, f"Changed input {f}")
        if f.suffix == ".lean" and f != Path("Audit.lean"):
            paths.append(f)

    modules = {".".join(p.with_suffix("").parts): p for p in paths}
    require(len(modules) == 1038 and "Erdos672" in modules, "Incomplete source set.")
    out = Path(tempfile.mkdtemp(prefix=".replay-", dir=ROOT))
    objects, logs = out / "lib", out / "logs"
    objects.mkdir()
    logs.mkdir()
    print("Build directory", out, flush=True)
    # Keep the dependency paths provided by Lake, excluding this library's build.
    external = []
    for item in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not item:
            continue
        p = Path(item).resolve()
        if p == ROOT or (ROOT / ".lake/build").resolve() in (p, *p.parents):
            continue
        if any((p / n).exists() for n in ("OAI", "Next672", "Step672", "Erdos672.olean")):
            raise RuntimeError(f"An existing proof is visible in {p}")
        external.append(str(p))
    os.environ["LEAN_PATH"] = os.pathsep.join([str(objects), *external])
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    deps = {}
    users = collections.defaultdict(list)
    for name, path in modules.items():
        refs = {n.replace("«", "").replace("»", "") for n in IMPORT.findall(path.read_text(encoding="utf-8"))}
        local = refs & modules.keys()
        for ref in refs - local:
            require(ref.split(".")[0] in {"Mathlib", "Lean", "Std", "Init"}, f"Missing module {ref}")
        deps[name] = local
        for imp in local:
            users[imp].append(name)

    def lean(name, path, extra):
        log = logs / (name + ".log")
        args = ["lean", "-j1", "-s65536", "-DautoImplicit=false", "-DElab.async=false",
                *extra, str(path)]
        with log.open("xb") as stream:
            p = subprocess.run(args, stdout=stream, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8", errors="replace")
        if p.returncode or any(s in text for s in ("declaration uses 'sorry'", "sorryAx", "error:")):
            raise RuntimeError(f"{name} failed. Inspect {log}\n{text[-2000:]}")
        return text

    def build(name):
        dest = objects / modules[name].with_suffix(".olean")
        dest.parent.mkdir(exist_ok=True, parents=True)
        lean(name, modules[name], ["-o", str(dest)])

    heights = {}
    def height(name):
        if name not in heights:
            heights[name] = 1 + max((height(n) for n in users[name]), default=0)
        return heights[name]

    start = time.monotonic()
    ready = [(-height(name), name) for name in modules if not deps[name]]
    heapq.heapify(ready)
    pending = {}
    count = 0
    with cf.ThreadPoolExecutor(opts.jobs) as pool:
        while ready or pending:
            while ready and len(pending) < opts.jobs:
                _, name = heapq.heappop(ready)
                pending[pool.submit(build, name)] = name
            finished, _ = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for future in finished:
                name = pending.pop(future)
                future.result()
                count += 1
                if count % 50 == 0 or count == len(modules):
                    print(count, "/", len(modules), name, round(time.monotonic() - start, 1), flush=True)
                for user in users[name]:
                    deps[user].remove(name)
                    if not deps[user]:
                        heapq.heappush(ready, (-height(user), user))
    require(count == len(modules), "Incomplete build")
    audit = lean("Audit", Path("Audit.lean"), [])
    print(audit)
    required = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(encoding="utf-8"), re.M)
    require(len(required) == 11 and "Erdos672.product_ne_power" in required, "Incomplete audit")
    for symbol in required:
        entries = re.findall(r"'" + re.escape(symbol) + r"' depends on axioms:\s*\[([^\]]*)\]", audit)
        require(len(entries) == 1, f"Missing report for {symbol}")
        axioms = {s.strip() for s in entries[0].split(",") if s.strip()}
        require(axioms <= ALLOWED, f"Unexpected axioms for {symbol}: {axioms}")
    print(f"PASS. Rebuilt {count} proof modules and checked {len(required)} axiom lists.")
    print("To replay the full import closure with leanchecker, prepend", objects, "to LEAN_PATH.")


if __name__ == "__main__":
    main()
