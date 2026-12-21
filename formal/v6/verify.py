"""Rebuild the SAQG Lean project, then check the recorded axiom sets. Python 3.10+."""
import argparse
from pathlib import Path
import csv
import hashlib
import json
import os
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}
VARIANT = 'audit/replay-variants/s35-massive/SAQGSection35SpatialAudit.lean'
CHECKS = ROOT / 'checks'


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(*cmd):
    print('+', *cmd, flush=True)
    subprocess.run(cmd, cwd=ROOT, check=True)


def sources():
    names = set()
    for entry in (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, path = entry.split('  ', 1)
        file = ROOT / path
        require(file.is_file() and hashlib.sha256(file.read_bytes()).hexdigest() == digest,
                'Missing file or hash mismatch: ' + path)
        require(path not in names, 'Duplicate checksum entry: ' + path)
        names.add(path)
    pinned = {f for f in names if f.endswith('.lean') and not f.startswith('checks/')}
    require(VARIANT in pinned and len(pinned) == 2896, 'Invalid source inventory')
    print(f'Checked {len(names)} release files, including {len(pinned)} archived Lean sources.')
    return pinned


def audit(file, expected=None):
    cmd = ['lake', 'env', 'lean']
    if file == 'checks/JointSix.lean':
        cmd.append('-DwarningAsError=true')
    cmd.append(file)
    print('+', *cmd, flush=True)
    result = subprocess.run(cmd, cwd=ROOT, encoding='utf-8', errors='replace',
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        raise SystemExit(result.returncode)
    data = {}
    for name, raw in re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result.stdout):
        used = {s.strip() for s in raw.split(',') if s.strip()}
        require(used <= ALLOWED, f'Unexpected axiom set for {name}: {used}')
        data[name] = ','.join(sorted(used)) or '(none)'
    if expected is None:
        listed = set(re.findall(r'(?m)^#print axioms\s+(\S+)', (ROOT / file).read_text(encoding='utf-8')))
        require(set(data) == listed and data, 'Missing named reports for ' + file)
    else:
        diff = {k for k in data.keys() | expected.keys() if data.get(k) != expected.get(k)}
        require(not diff, f'Audit difference for {file}: {sorted(diff)[:12]}')
    print(f'{file}: {len(data)} distinct axiom reports verified.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--hashes', action='store_true', help='only verify distributed bytes')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--sections-25-31', action='store_true', help='build only the eight section entry points and audit their names')
    modes.add_argument('--dec22', action='store_true', help='only sections 2–8, 10–12 and 32–36')
    modes.add_argument('--six', action='store_true', help='build only the joint dependency chain and audit its six results')
    modes.add_argument('--section-09', action='store_true', help='build the registered-ring import roots and audit section 9')
    args = parser.parse_args()
    files = sources()
    if args.hashes:
        return
    v = subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True)
    require('version 4.37.1,' in v, v)
    print(v.strip())
    deps = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    with (CHECKS / 'Verified.tsv').open(encoding='utf-8') as f:
        rows = list(csv.reader(f, delimiter='\t'))[1:]
    full = {n: a for n, a, group in rows}
    six = {n: a for n, a, group in rows if group == 'JointSix'}
    require(len(rows) == len(full) == 7692 and len(six) == 6, 'Unexpected named audit inventory')
    os.environ.setdefault('LEAN_NUM_THREADS', '5')
    if args.section_09:
        config = json.loads((CHECKS / 'reference.json').read_text(encoding='utf-8'))
        targets = config['section09']['entries']
        require(len(set(targets)) == 3, 'Expected three section 9 import roots')
        run('lake', 'build', *('+' + n for n in targets))
    elif args.dec22:
        config = json.loads((CHECKS / 'reference.json').read_text(encoding='utf-8'))
        targets = config['dec22']['entries']
        require(len(set(targets)) == 29, 'Expected 29 entry points')
        run('lake', 'build', *('+' + n for n in targets))
    elif args.sections_25_31:
        config = json.loads((CHECKS / 'reference.json').read_text(encoding='utf-8'))
        targets = config['sections_25_to_31']['entries']
        require(len(set(targets)) == 8, 'Expected eight audit roots')
        run('lake', 'build', *('+' + n for n in targets))
    else:
        run('lake', 'build', '+UnifiedSpectrum', '+UnifiedResponse', '+FullBridge', '+PartitionBridge', '+CalibrationChain')
    for pkg in deps:
        path = ROOT / '.lake/packages' / pkg['name']
        actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=path, text=True).strip()
        require(actual == pkg['rev'], 'Dependency revision differs for ' + pkg['name'])
    if args.section_09:
        with (CHECKS / 'Section09Names.tsv').open(encoding='utf-8') as f:
            named = list(csv.reader(f, delimiter='\t'))[1:]
        expected = {n: full[n] for n, _, _ in named}
        require(len(named) == len(expected) == 752, 'Unexpected section 9 name inventory')
        audit('checks/Section09.lean', expected)
        return
    if args.dec22:
        with (CHECKS / 'Dec22Names.tsv').open(encoding='utf-8') as f:
            subset = list(csv.reader(f, delimiter='\t'))[1:]
        expected = {n: full[n] for n, _, _ in subset}
        require(len(subset) == len(expected) == 3099 and sum(t[2] == 'new' for t in subset) == 2344,
                'Unexpected December 22 name inventory')
        with (CHECKS / 'Dec22Modules.tsv').open(encoding='utf-8') as f:
            inventory = list(csv.reader(f, delimiter='\t'))[1:]
        require(len(inventory) == 1266 and sum(t[2] == 'new' for t in inventory) == 579,
                'Unexpected December 22 source inventory')
        missing = [n for n, _, _, _ in inventory if n not in files or not
                   (ROOT / '.lake/build/lib/lean' / (n[:-5] + '.olean')).is_file()]
        require(not missing, f'Unbuilt section files: {missing[:12]}')
        audit('checks/Dec22.lean', expected)
        print('Sections 2–8, 10–12 and 32–36: targeted build and named audit passed.')
        return
    if args.sections_25_31:
        with (CHECKS / 'SectionNames.tsv').open(encoding='utf-8') as f:
            names = list(csv.reader(f, delimiter='\t'))[1:]
        expected = {n: full[n] for n, _, _, _ in names}
        require(len(names) == len(expected) == 1757 and sum(bool(t[2]) for t in names) == 638,
                'Section name inventory mismatch')
        with (CHECKS / 'SectionModules.tsv').open(encoding='utf-8') as f:
            subset = list(csv.reader(f, delimiter='\t'))[1:]
        require(len(subset) == 519 and sum(t[2] == 'new' for t in subset) == 343,
                'Section source inventory mismatch')
        missing = [n for n, _, _ in subset if n not in files or not
                   (ROOT / '.lake/build/lib/lean' / (n[:-5] + '.olean')).is_file()]
        require(not missing, f'Unbuilt section files: {missing[:12]}')
        audit('checks/Sections25to31.lean', expected)
        print('Sections 25–31: build and named audit passed.')
        return
    audit('checks/JointSix.lean', six)
    if args.six:
        return
    run('lake', 'build')
    missing = [f for f in files - {VARIANT}
               if not (ROOT / '.lake/build/lib/lean' / (f[:-5] + '.olean')).is_file()]
    require(not missing, f'Unbuilt files: {missing[:12]}')
    audit(VARIANT)
    audit('checks/AllNamed.lean', full)
    print('Full build and named audit passed.')


if __name__ == '__main__':
    main()

