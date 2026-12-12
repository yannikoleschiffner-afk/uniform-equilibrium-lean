"""Build the proof of uniform equilibrium and check its main results. Pass --deep to replay the export."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

base = Path(__file__).resolve().parent
project = base.parent / 'lean'
root = project / 'UniformEquilibrium.lean'
axioms = {'Classical.choice', 'propext', 'Quot.sound'}
env = os.environ.copy()
env['PATH'] = str(Path.home() / '.elan' / 'bin') + os.pathsep + env['PATH']
lake = shutil.which('lake', path=env['PATH']) or 'lake'
log = []


def note(line):
    print(line, flush=True)
    log.append(line)


def run(args, *, data=None, out=subprocess.PIPE, check=True):
    r = subprocess.run(args, cwd=project, env=env, input=data, stdout=out,
                       stderr=subprocess.PIPE, encoding='utf-8', errors='replace')
    text = (r.stdout or '') + '\n' + r.stderr
    if check and r.returncode:
        raise RuntimeError('\n'.join(s for s in text.splitlines()
                                     if 'designed for use with the module system' not in s)[-5000:])
    return r.returncode, text.strip()


def proof_sources():
    """Track local imports of the actual build, excluding experimental modules."""
    imported = set()
    todo = [root]
    while todo:
        p = todo.pop()
        if p in imported:
            continue
        imported.add(p)
        src = p.read_text(encoding='utf-8')
        if re.search(r'\b(sorry|sorryAx|admit|native_decide)\b|^\s*axiom\s', src, re.M):
            raise RuntimeError(f'Check proof source for a placeholder or unverified declaration: {p}')
        for line in src.splitlines():
            imp = re.match(r'\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', line)
            if imp and imp[1].split('.')[0] in ('UniformEquilibrium', 'QuittingGames'):
                todo.append(project.joinpath(*imp[1].split('.')).with_suffix('.lean'))
    return sorted(imported)


def snapshot():
    paths = [project / 'lean-toolchain', project / 'lakefile.toml',
             project / 'lake-manifest.json', *proof_sources()]
    return {str(p.relative_to(project).as_posix()): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in paths}


def replay(names):
    bindir = Path(run([lake, 'env', 'lean', '--print-prefix'])[1].splitlines()[-1]) / 'bin'
    definitions = ['UE.Game.Target', 'UE.Game.Uniform', 'UE.Game.Pass',
                   'UE.Game.Statewise', 'UE.Game.Anchor', 'UE.Deviation', 'UE.productLaw',
                   'UE.Game.stage', 'UE.Game.stream', 'UE.avg', 'UE.disc']

    def tool(name):
        return str(bindir / (name + ('.exe' if os.name == 'nt' else '')))

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        exp = tmp / 'selected.ndjson'
        with exp.open('wb') as fh:
            run([lake, 'env', tool('leanexport'), 'UniformEquilibrium', '--',
                 *names, *definitions], out=fh)
        if not exp.stat().st_size:
            raise RuntimeError('No proof export')
        note(f'Exported {len(names)} theorems, {len(definitions)} definitions and their dependencies ({exp.stat().st_size} bytes).')
        for name, args, pattern in [
            ('leanchecker', ['--from-export', str(exp)], 'accepts'),
            ('leanchecker-paranoid', ['--from-export', str(exp)], 'accepts'),
            ('con-leche', [str(exp)], 'accepted')]:
            _, out = run([tool(name), *args])
            ok = next((s for s in out.splitlines() if pattern in s), None)
            if not ok:
                raise RuntimeError(out[-1500:])
            note(name + '   ' + ok.strip())
        pp = tmp / 'print.txt'
        pp.touch()
        cfg = tmp / 'nanoda.json'

        def nanoda(allowed):
            cfg.write_text(json.dumps({
                'export_file_path': str(exp), 'use_stdin': False, 'num_threads': 4,
                'stack_size_bytes': 1 << 30, 'permitted_axioms': sorted(allowed),
                'unpermitted_axiom_hard_error': True, 'nat_extension': True,
                'string_extension': True, 'print_success_message': True, 'pp_declars': definitions + names,
                'pp_output_path': str(pp), 'pp_to_stdout': False}), encoding='utf-8')
            return run([tool('nanoda_bin'), str(cfg)], check=False)

        code, result = nanoda(axioms)
        msg = re.search(r'Checked \d+ declarations with no (?:typechecker )?errors', result)
        if code or not msg:
            raise RuntimeError(result[-1500:])
        note('nanoda   ' + msg.group())
        printed = pp.read_text(encoding='utf-8')
        for n in names + definitions:
            if not re.search(r'^' + ('theorem' if n in names else 'def') + ' ' + re.escape(n)
                             + r'(?:\.\{[^}]*\})?\s*[:({]', printed, re.M):
                headers = [s for s in printed.splitlines() if s.startswith(('def ', 'theorem '))]
                raise RuntimeError(f'Missing expected declaration {n}\n{headers}\n{result[-1200:]}')
        (base / 'lean-statements.txt').write_text(printed, encoding='utf-8')
        note('Confirmed the theorem and definition names in the independent printout.')
        code, result = nanoda(axioms - {'Classical.choice'})
        if not code or 'unpermitted axiom' not in result or 'Classical.choice' not in result:
            raise RuntimeError('Failed negative control\n' + result[-1500:])
        note('Negative control passed. Nanoda rejected the same export with Classical.choice forbidden.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deep', action='store_true')
    args = parser.parse_args()
    start = snapshot()
    text = root.read_text(encoding='utf-8')
    names = re.findall(r'^#print axioms (\S+)$', text, re.M)
    if not names or len(set(names)) != len(names):
        raise RuntimeError('Missing or duplicated result names')
    if not {'UE.main', 'UE.Game.uniform_equilibrium'} <= set(names):
        raise RuntimeError('The endpoint or its explicit formulation is missing.')
    note(f'Uniform equilibrium. Checking UE.main : UE.Game.Target and the explicit payoff inequalities among {len(names)} theorems.')
    note(run([lake, 'env', 'lean', '--version'])[1].splitlines()[-1])
    _, out = run([lake, 'build', '+UniformEquilibrium'])
    if 'sorryAx' in out or 'uses \x60sorry\x60' in out or 'uses \u0027sorry\u0027' in out:
        raise RuntimeError('Unexpected proof placeholder')
    note('Lake build succeeded.')
    _, out = run([lake, 'env', 'lean', '--stdin'], data='import UniformEquilibrium\nexample : UE.Game.Target := UE.main\n'
                 + '\n'.join('#print axioms ' + n for n in names) + '\n')
    for n in names:
        m = re.search(re.escape("'" + n + "'") + r' depends on axioms:\s*\[([^\]]*)\]', out)
        if not m or not set(a.strip() for a in m[1].split(',')) <= axioms:
            raise RuntimeError('Axiom check failed for ' + n + '\n' + out[-3500:])
        note(n + '   ' + m[1])
    if args.deep:
        replay(names)
    if start != snapshot():
        raise RuntimeError('Inputs changed while checking. Rerun verification.')
    note('SHA-256 of build inputs relative to lean/')
    for path, digest in start.items():
        note(digest + '  ' + path)
    dest = base / ('lean-replay.txt' if args.deep else 'lean-build.txt')
    dest.write_text('\n'.join(log) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
