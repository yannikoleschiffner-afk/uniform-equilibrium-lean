"""Replay the normalized theorem stated directly in terms of finite tables."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

base = Path(__file__).resolve().parent
project = base.parent / 'lean'
pin = (project / 'lean-toolchain').read_text(encoding='utf-8').strip()
tools = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains"
bindir = tools / pin.replace("/", "--").replace(":", "---") / "bin"
packages = sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean"))
allowed = {'Classical.choice', 'propext', 'Quot.sound'}
inputs = base / 'Statement.lean'
names = ['Paper.Lottery', 'Paper.Move', 'Paper.Past', 'Paper.Behavior', 'Paper.Plan',
         'Paper.expected', 'Paper.expected._f', 'Paper.average', 'Paper.discounted',
         'Paper.Statement', 'Paper.uniform']
env = os.environ.copy()
env['PATH'] = str(bindir) + os.pathsep + env['PATH']
log = []


def note(message):
    print(message, flush=True)
    log.append(message)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def check(tmp):
    def run(tool, *args, out=subprocess.PIPE):
        binary = bindir / (tool + ('.exe' if os.name == 'nt' else ''))
        r = subprocess.run([binary, *args], cwd=tmp, env=env, stdout=out,
                           stderr=subprocess.PIPE, encoding='utf-8', errors='replace')
        msg = ((r.stdout or '') + '\n' + r.stderr).strip()
        if r.returncode:
            raise RuntimeError(msg[-3000:])
        return msg

    env['LEAN_PATH'] = os.pathsep.join(map(str, (tmp, project / '.lake/build/lib/lean', *packages)))
    src = tmp / inputs.name
    src.write_bytes(inputs.read_bytes())
    note('Statement.lean SHA-256 ' + digest(src))
    note(run('lean', '--version'))
    out = run('lean', '-o', 'Statement.olean', src.name)
    note(out)
    found = re.search(r"'Paper.uniform' depends on axioms:\s*\[([^\]]*)\]", out)
    if not found or set(a.strip() for a in found[1].split(',')) != allowed:
        raise RuntimeError('Unexpected axiom report for the independent statement')
    exp = tmp / 'statement.ndjson'
    with exp.open('wb') as f:
        run('leanexport', 'Statement', '--', 'Paper.uniform', out=f)
    note(f'Exported Paper.uniform and its dependencies ({exp.stat().st_size} bytes).')
    note('Export SHA-256 ' + digest(exp))
    pp = tmp / 'pp.txt'
    pp.touch()
    cfg = tmp / 'nanoda.json'
    cfg.write_text(json.dumps({
        'export_file_path': str(exp), 'use_stdin': False, 'num_threads': 4,
        'stack_size_bytes': 1 << 30, 'permitted_axioms': sorted(allowed),
        'unpermitted_axiom_hard_error': True, 'nat_extension': True,
        'string_extension': True, 'print_success_message': True, 'pp_declars': names,
        'pp_output_path': str(pp), 'pp_to_stdout': False}), encoding='utf-8')
    result = run('nanoda_bin', cfg)
    note(result)
    if not re.search(r'Checked \d+ declarations with no (?:typechecker )?errors', result):
        raise RuntimeError('No Nanoda success report')
    printed = pp.read_text(encoding='utf-8')
    for name in names:
        if not re.search(r'^(?:theorem|def|abbrev|opaque) ' + re.escape(name)
                         + r'(?:\.\{[^}]*\})?\s*[:({]', printed, re.M):
            raise RuntimeError(f'Missing expected declaration {name}\n' + '\n'.join(
                s for s in printed.splitlines() if s.startswith(('def ', 'theorem ', 'opaque '))))
    if digest(src) != digest(inputs):
        raise RuntimeError('Source changed during verification')
    log.append(printed)
    note('Verified the list of printed declarations. Their definitions are included above for inspection.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        check(Path(d))
    (base / 'statement-replay.txt').write_text('\n'.join(log) + '\n', encoding='utf-8')
