"""Rebuild just the local imports of UniformEquilibrium, then replay both endpoints.

Run with Python 3.11+ after the pinned elan toolchain and external Lake packages
have been installed. No project build cache or Lake command is used.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import tomllib


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent / "lean"
TARGET = Path("UniformEquilibrium.lean")
ENDPOINTS = ("UE.main", "UE.Game.uniform_equilibrium")
AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
CONFIG = tuple(map(Path, ("lean-toolchain", "lakefile.toml", "lake-manifest.json")))


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def compiler_options(table, prefix=""):
    """Convert TOML's nested tables back to Lean's dotted option names."""
    for key, value in table.items():
        name = prefix + key
        if isinstance(value, dict):
            yield from compiler_options(value, name + ".")
        else:
            yield f"-D{name}={str(value).lower() if isinstance(value, bool) else value}"


def rebuild(tmp, workers, log):
    source, obj = tmp / "src", tmp / "lib"
    source.mkdir()
    obj.mkdir()
    hashes = {p: digest(PROJECT / p) for p in CONFIG}
    pin = (PROJECT / CONFIG[0]).read_text(encoding="utf-8").strip()
    tools = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains"
    bindir = tools / pin.replace("/", "--").replace(":", "---") / "bin"
    packages = sorted((PROJECT / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env = os.environ.copy()
    env.pop("LEAN_SYSROOT", None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, (obj, *packages)))
    env["LEAN_SRC_PATH"] = str(source)
    env["PATH"] = str(bindir) + os.pathsep + env["PATH"]

    def run(tool, *args, data=None, out=subprocess.PIPE, environment=env):
        executable = bindir / (tool + (".exe" if os.name == "nt" else ""))
        proc = subprocess.run([executable, *args], cwd=source, env=environment,
                              input=data, stdout=out, stderr=subprocess.PIPE,
                              encoding="utf-8", errors="replace")
        messages = ((proc.stdout or "") + "\n" + proc.stderr).strip()
        if proc.returncode:
            raise RuntimeError(f"{tool} {args} failed ({proc.returncode})\n{messages[-8000:]}")
        return messages

    log(run("lean", "--version"))
    log(f"Tool directory: {bindir}")
    log("LEAN_PATH=" + env["LEAN_PATH"])
    # Ask Lean to parse headers, including public imports. Use the actual source
    # tree only for resolving source paths at this stage, never for object lookup.
    discovery = dict(env, LEAN_SRC_PATH=os.pathsep.join(
        map(str, (PROJECT, *(p.parents[3] for p in packages)))))
    graph = {}
    todo = {TARGET}
    while todo:
        path = todo.pop()
        original, copy = PROJECT / path, source / path
        data = original.read_bytes()
        hashes[path] = hashlib.sha256(data).hexdigest()
        copy.parent.mkdir(parents=True, exist_ok=True)
        copy.write_bytes(data)
        deps = run("lean", "--src-deps", path, environment=discovery)
        graph[path] = {p.relative_to(PROJECT) for p in map(Path, deps.splitlines())
                       if p.is_relative_to(PROJECT) and not p.is_relative_to(PROJECT / ".lake")}
        todo.update(graph[path] - graph.keys())

    settings = tomllib.loads((PROJECT / "lakefile.toml").read_text(encoding="utf-8"))["leanOptions"]
    options = ["-j3", *compiler_options(settings)]
    log(f"Fresh source copies: {len(graph)}. Empty object directory: {obj}")
    log(f"At most {workers} concurrent processes. lean {' '.join(options)} -o <object> <source>")
    log("SHA-256 before compilation (paths relative to lean/)")
    for path, checksum in sorted(hashes.items()):
        log(f"{checksum}  {path.as_posix()}")

    def compile_one(path):
        output = obj / path.with_suffix(".olean")
        output.parent.mkdir(exist_ok=True, parents=True)
        messages = run("lean", *options, "-o", output, path)
        if not output.is_file() or "sorryAx" in messages or re.search(r"uses .sorry.", messages):
            raise RuntimeError(f"Missing object or placeholder in {path}\n{messages[-3000:]}")

    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    active, completed = {}, 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while order.is_active():
            for path in sorted(order.get_ready()):
                active[pool.submit(compile_one, path)] = path
            for job in wait(active, return_when=FIRST_COMPLETED).done:
                job.result()
                path = active.pop(job)
                order.done(path)
                completed += 1
                log(f"Built {completed}/{len(graph)} {path.as_posix()}")

    probe = "import UniformEquilibrium\nexample : UE.Game.Target := UE.main\n"
    probe += "".join(f"#print axioms {n}\n" for n in ENDPOINTS)
    report = run("lean", "--stdin", data=probe)
    log(probe.strip())
    log(report)
    for name in ENDPOINTS:
        match = re.search(re.escape(f"'{name}' depends on axioms:") + r"\s*\[([^\]]*)\]", report)
        if not match or {x.strip() for x in match[1].split(",")} != AXIOMS:
            raise RuntimeError(f"Unexpected axiom report for {name}")

    export = tmp / "endpoints.ndjson"
    with export.open("wb") as stream:
        run("leanexport", "UniformEquilibrium", "--", *ENDPOINTS, out=stream)
    log(f"Endpoint export: {export.stat().st_size} bytes, SHA-256 {digest(export)}")
    config, printed = tmp / "nanoda.json", tmp / "endpoints.txt"
    printed.touch()
    config.write_text(json.dumps({
        "export_file_path": str(export), "use_stdin": False, "num_threads": 4,
        "stack_size_bytes": 1 << 30, "permitted_axioms": sorted(AXIOMS),
        "unpermitted_axiom_hard_error": True, "nat_extension": True,
        "string_extension": True, "print_success_message": True, "pp_declars": ENDPOINTS,
        "pp_output_path": str(printed), "pp_to_stdout": False}), encoding="utf-8")
    log("Nanoda permitted axioms: " + ", ".join(sorted(AXIOMS)))
    result = run("nanoda_bin", config)
    log(result)
    if not re.search(r"Checked \d+ declarations with no (?:typechecker )?errors", result):
        raise RuntimeError("No Nanoda success report")
    declarations = printed.read_text(encoding="utf-8")
    for name in ENDPOINTS:
        if not re.search(r"^theorem " + re.escape(name) + r"(?:\.\{[^}]*\})?\s*[:({]", declarations, re.M):
            raise RuntimeError(f"Missing exported theorem {name}")
    log(declarations.strip())
    for path, checksum in hashes.items():
        if (digest(PROJECT / path) != checksum or
                (path in graph and digest(source / path) != checksum)):
            raise RuntimeError(f"Input changed: {path}")
    log(f"All {len(graph)} sources, their copies and the three configuration files "
        "match their initial SHA-256 hashes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=7)
    args = parser.parse_args()
    start = time.monotonic()
    with (HERE / "lean-isolated.txt").open("w", encoding="utf-8", buffering=1) as stream:
        def log(message):
            print(message, file=stream)

        log("Isolated Lean rebuild started " + datetime.now(timezone.utc).isoformat())
        try:
            with tempfile.TemporaryDirectory(dir=HERE, prefix="isolated-") as work:
                rebuild(Path(work), args.jobs, log)
        except Exception as exc:
            log(f"FAILED: {exc}")
            raise
        log(f"PASS. Completed in {time.monotonic() - start:.1f} seconds.")


if __name__ == "__main__":
    main()
