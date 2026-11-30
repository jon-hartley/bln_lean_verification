#!/usr/bin/env python3
"""Fail-closed verification driver for the certificate-free BLN branch.
A source audit alone is not a Lean verification. The success status is written
only after a real build, explicit theorem-type checks, and named axiom audits.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "BLN.Analytic.proposed_refinement_inputs",
    "BLN.Analytic.balanced_endpoint_target_uniform_draft",
    "BLN.Analytic.balanced_endpoint_target",
    "BLN.Analytic.endpoint_increment_target",
    "BLN.Geometry.neighborlinessThreshold_eq_endpointCriticalMinimum",
    "BLN.Geometry.neighborlinessThreshold_eq_balanced_endpoint",
    "BLN.Geometry.neighborlinessThreshold_lt_unbalanced_endpoint",
    "BLN.Geometry.neighborlinessThreshold_strictly_decreases",
    "BLN.Geometry.hasExposedNeighborlyArcs_neighborlinessThreshold",
}
TOOLCHAIN = "leanprover/lean4:v4.19.0"
MATHLIB_REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|axiom|unsafe|"
    r"skipKernelTC|all_dimensions_certificate|dimensionCheck|splitCheck|baselineCheck|"
    r"dimensionData|caseData|CaseCertified|RationalRadicalCondition|"
    r"balanced_endpoint_target_of_finite_checks|finiteTangent_margin_of_dimensionCheck|"
    r"rational_tangent_margin|certificate_k\d+)\b|"
    r"\bBLN\.(?:Finite\b|FiniteCertificates\b|FiniteAll\b|FiniteCertificate\b|"
    r"FiniteAnalyticConnection\b|OddFiniteConnection\b|BalancedAssembly\b)"
)


def uncomment(text: str) -> str:
    """Remove nested Lean comments and string contents; retain code and newlines."""
    out = []
    i = depth = 0
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '/-': depth += 1; i += 2
            elif pair == '-/': depth -= 1; i += 2; out.append(' ')
            else:
                if text[i] == '\n': out.append('\n')
                i += 1
        elif pair == '/-': depth = 1; i += 2; out.append(' ')
        elif pair == '--':
            end = text.find('\n', i)
            i = len(text) if end == -1 else end
        elif text[i] == '"':
            out.append(' '); i += 1
            while i < len(text):
                if text[i] == '\\': i += 2
                elif text[i] == '"': i += 1; break
                else:
                    if text[i] == '\n': out.append('\n')
                    i += 1
        else: out.append(text[i]); i += 1
    if depth: raise ValueError('Unclosed block comment')
    return ''.join(out)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_audit() -> dict:
    paths = [ROOT/'BLN.lean', *sorted((ROOT/'BLN').rglob('*.lean'))]
    modules = {p.relative_to(ROOT).with_suffix('').as_posix().replace('/', '.'): p for p in paths}
    reachable = set()
    graph = {}
    for name, p in modules.items():
        clean = uncomment(p.read_text(encoding='utf-8'))
        forbidden = FORBIDDEN.search(clean)
        if forbidden: raise ValueError(f'Forbidden proof/checker token {forbidden.group()} in {p.relative_to(ROOT)}')
        deps = []
        for line in re.findall(r'^\s*import\s+([^\n]+)', clean, re.M):
            deps.extend(x for x in line.split() if x == 'BLN' or x.startswith('BLN.'))
        graph[name] = deps
    def visit(name):
        if name in reachable: return
        if name not in modules: raise ValueError(f'Missing local import: {name}')
        reachable.add(name)
        for dep in graph[name]: visit(dep)
    visit('BLN')
    if reachable != set(modules):
        raise ValueError(f'Local modules outside root import closure: {sorted(set(modules)-reachable)}')
    audit = ROOT/'AuditUniform.lean'
    audit_clean = uncomment(audit.read_text(encoding='utf-8'))
    if FORBIDDEN.search(audit_clean): raise ValueError('Forbidden token in AuditUniform.lean')
    actual = set(re.findall(r'^\s*#print axioms\s+([^\s]+)', audit_clean, re.M))
    if actual != EXPECTED: raise ValueError(f'Axiom audit targets differ: {actual ^ EXPECTED}')
    if (ROOT/'lean-toolchain').read_text().strip() != TOOLCHAIN:
        raise ValueError('Lean toolchain pin changed')
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    if mathlib['rev'] != MATHLIB_REV: raise ValueError('Mathlib revision pin changed')
    files = [*paths, audit, ROOT/'lean-toolchain', ROOT/'lake-manifest.json', ROOT/'lakefile.toml', Path(__file__)]
    return {
        'reachable_modules': sorted(reachable),
        'module_count': len(reachable),
        'no_legacy_certificate_checkers_in_local_source': True,
        'source_hashes': {p.relative_to(ROOT).as_posix(): sha(p) for p in files},
        'pinned_toolchain': TOOLCHAIN,
        'pinned_mathlib_rev': MATHLIB_REV,
    }


def parse_axioms(text):
    """Accept exactly the expected named reports; handle axiom-free declarations."""
    parsed = {}
    for m in re.finditer(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", text, re.M):
        name = m.group(1)
        if name in parsed: raise ValueError(f'Duplicate axiom report for {name}')
        parsed[name] = sorted({x.strip() for x in (m.group(2) or '').split(',') if x.strip()})
    return parsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cold', action='store_true', help='Remove only the local project build directory; keep dependency caches.')
    parser.add_argument('--fetch-cache', action='store_true', help='Fetch pinned dependencies and their mathlib cache with Lake.')
    parser.add_argument('--preflight-only', action='store_true', help='Run source checks only; never report Lean verification.')
    parser.add_argument('--output-dir', type=Path, default=ROOT/'verification_run')
    args = parser.parse_args()
    logs = args.output_dir.resolve(); logs.mkdir(parents=True, exist_ok=True)
    status = {'status': 'STARTED_NOT_VERIFIED', 'commands': []}
    def record(state, message=None):
        status['status'] = state
        if message is not None: status['message'] = message
        (logs/'status.json').write_text(json.dumps(status, indent=2)+'\n')
        if message: print(message, flush=True)
    def run(label, command):
        print('$ ' + ' '.join(command), flush=True)
        with (logs/(label+'.log')).open('w', encoding='utf-8') as f:
            with subprocess.Popen(command, cwd=ROOT, text=True, encoding='utf-8', errors='replace', stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
                for line in proc.stdout:
                    sys.stdout.write(line); sys.stdout.flush(); f.write(line); f.flush()
                rc = proc.wait()
        status['commands'].append({'name': label, 'command': command, 'returncode': rc})
        text = (logs/(label+'.log')).read_text()
        if rc != 0: raise RuntimeError(f'{label} failed (exit {rc}); see {label}.log')
        if re.search(r"\bsorryAx\b|declaration uses ['\"]?sorry\b", text):
            raise RuntimeError(f'Proof admission found in {label}.log')
        return text
    try:
        record('SOURCE_AUDIT_RUNNING')
        preflight = source_audit()
        (logs/'source-audit.json').write_text(json.dumps(preflight, indent=2)+'\n')
        print(f"Source audit passed: {preflight['module_count']} reachable modules, no legacy checker declarations/imports.", flush=True)
        if args.preflight_only:
            record('STATIC_CHECKS_PASSED_NOT_VERIFIED', 'Source checks only. No Lean build or theorem verification performed.')
            return 0
        if not shutil.which('lake') or not shutil.which('lean'):
            record('BLOCKED_NO_TOOLCHAIN', 'Lean/Lake unavailable; no Lean kernel verification has occurred.')
            return 2
        if args.fetch_cache:
            run('cache', ['lake','exe','cache','get'])
        v = run('version', ['lake','env','lean','--version'])
        if not re.search(r'version\s+4\.19\.0(?=[,\s)])', v): raise RuntimeError('Unexpected Lean version')
        manifest = json.loads((ROOT/'lake-manifest.json').read_text())
        for p in manifest['packages']:
            package = ROOT/manifest['packagesDir']/p['name']
            if p['type'] == 'git':
                rev = run('pin-'+p['name'], ['git','-C',str(package),'rev-parse','HEAD']).strip()
                if rev != p['rev']: raise RuntimeError(f"Dependency revision mismatch: {p['name']}")
                dirty = run('clean-'+p['name'], ['git','-C',str(package),'status','--porcelain','--untracked-files=no']).strip()
                if dirty: raise RuntimeError(f"Modified tracked dependency files: {p['name']}")
        if args.cold:
            build = ROOT/'.lake'/'build'
            if build.is_symlink(): raise RuntimeError('Unexpected symlink at local build directory')
            if build.exists(): shutil.rmtree(build)
        # Build the complete local import graph, then check exact theorem types.
        run('build', ['lake','build','BLN'])
        result = run('axioms', ['lake','env','lean','AuditUniform.lean'])
        dependencies = parse_axioms(result)
        if set(dependencies) != EXPECTED:
            raise RuntimeError(f'Named axiom audit reports differ from required set: {set(dependencies)^EXPECTED}')
        for name, axioms in dependencies.items():
            if not set(axioms) <= ALLOWED_AXIOMS:
                raise RuntimeError(f'{name} uses nonstandard axioms: {axioms}')
        (logs/'axiom-dependencies.json').write_text(json.dumps(dependencies, indent=2)+'\n')
        postflight = source_audit()
        if postflight['source_hashes'] != preflight['source_hashes']:
            raise RuntimeError('Source files changed during verification')
        status['module_count'] = preflight['module_count']
        status['audited_theorems'] = sorted(dependencies)
        status['cold_local_build_requested'] = args.cold
        record('BUILD_AND_NAMED_AXIOM_AUDIT_PASSED', 'Lean build, explicit theorem-type checks and all named axiom audits passed. Review logs before release.')
        return 0
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as e:
        record('FAILED_NOT_VERIFIED', str(e))
        return 1


if __name__ == '__main__':
    sys.exit(main())
