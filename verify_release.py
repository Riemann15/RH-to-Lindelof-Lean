#!/usr/bin/env python3
"""Fresh sequential Lean build of RH => Lindelof; run with lake env python."""
import hashlib, json, os, re, subprocess, sys, tempfile, urllib.request
from pathlib import Path
ROOT = Path(__file__).resolve().parent
PIN = 'e9906138410f8f76ca66b9bc252d0993f3ee348c'
MATHLIB = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'
PREFIX = 'PrimeNumberTheoremAnd.'
TARGET = PREFIX+'Mathlib.NumberTheory.LSeries.RiemannZetaConvexity'
BASE = 'https://raw.githubusercontent.com/AlexKontorovich/PrimeNumberTheoremAnd/'+PIN+'/'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
REQUIRED = {'LindelofDisks.'+n for n in ['threeCircles_proof','differentiableOn_of_exp_lift','critical_ball_simplyConnected','normalizedLog_of_RH','sublog_eventually','sublog_of_log_bounds','small_log_of_zeta','large_log_of_zeta','lindelof_from_RH_and_zeta_bounds','zeta_center_bounds','zeta_inner_bound','lindelof_of_rh_and_outer','zeta_outer_linear_pnt','lindelof_of_riemann_hypothesis']}

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(m, suffix): return Path(*m.split('.')).with_suffix(suffix)
def imports(s):
    for line in s.splitlines():
        m = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)',line)
        if m:
            yield from (w for w in m[1].split('--',1)[0].split() if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',w))

def main(log):
    def say(s): print(s,flush=True); log.write(s+'\n'); log.flush()
    if (ROOT/'lean-toolchain').read_text().strip()!=TOOLCHAIN: raise RuntimeError('Wrong toolchain file')
    if 'LEAN_PATH' not in os.environ: raise RuntimeError('Use lake env python verify_release.py')
    manifest=ROOT/'lake-manifest.json'
    packages=json.loads(manifest.read_text())['packages']
    if not any(p.get('name')=='mathlib' and p.get('rev')==MATHLIB for p in packages): raise RuntimeError('Unexpected Mathlib revision')
    say('MATHLIB '+MATHLIB); say('PNT+ '+PIN); say('MANIFEST SHA256 '+digest(manifest))
    version=subprocess.check_output(['lean','--version'],cwd=ROOT,text=True).strip(); say(version)
    if '4.37.0-rc1' not in version: raise RuntimeError('Wrong Lean executable')
    local=json.loads((ROOT/'proof_modules.json').read_text())
    hashes_path=ROOT/'local_source_hashes.json'
    if hashes_path.exists():
        for name,expected in json.loads(hashes_path.read_text()).items():
            if digest(ROOT/name)!=expected: raise RuntimeError('Source hash mismatch: '+name)
    expected_path=ROOT/'pnt_source_hashes.json'
    expected=json.loads(expected_path.read_text()) if expected_path.exists() else {}
    src=ROOT/'PNTOuterPort'/'src'; src.mkdir(parents=True,exist_ok=True)
    order=[]; active=set(); done=set(); observed={}
    def visit(m):
        if m in done: return
        if m in active: raise RuntimeError('Import cycle '+m)
        active.add(m); p=src/rel(m,'.lean'); name=rel(m,'.lean').as_posix()
        # Always obtain the pinned source, unless a local byte hash was recorded in the exact snapshot.
        if not (p.exists() and name in expected and digest(p)==expected[name]):
            say('FETCH '+m)
            with urllib.request.urlopen(BASE+name,timeout=90) as f: data=f.read()
            p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(data)
        observed[name]=digest(p)
        if expected and observed[name]!=expected.get(name): raise RuntimeError('Upstream hash mismatch '+name)
        imps=list(imports(p.read_text(encoding='utf-8-sig')))
        if 'Mathlib' in imps: raise RuntimeError('Unexpected broad Mathlib import '+m)
        for dep in imps:
            if dep.startswith(PREFIX): visit(dep)
        active.remove(m); done.add(m); order.append(m)
    visit(TARGET)
    if len(order)!=14 or (expected and set(expected)!=set(observed)): raise RuntimeError('Unexpected PNT+ import closure')
    (ROOT/'pnt-observed-hashes.json').write_text(json.dumps(observed,indent=2,sort_keys=True)+'\n')
    reports={}
    with tempfile.TemporaryDirectory(prefix='lindelof-v7-') as tmp:
        out=Path(tmp).resolve(); env=os.environ.copy()
        env['LEAN_PATH']=os.pathsep.join([str(out)]+[str((ROOT/p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p])
        def build(m, base):
            p=base/rel(m,'.lean'); obj=out/rel(m,'.olean'); obj.parent.mkdir(parents=True,exist_ok=True)
            say('COMPILE '+m+' SHA256 '+digest(p))
            lines=[]
            with subprocess.Popen(['lean','-o',str(obj),str(p.relative_to(base))],cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace') as proc:
                for line in proc.stdout: lines.append(line); say(line.rstrip('\r\n'))
                rc=proc.wait()
            s=''.join(lines)
            if rc or re.search(r'(?im)\b(?:error(?:\([^\n]*\))?:|sorryAx)\b|declaration uses .sorry.|\bpanic\b',s): raise RuntimeError('Failed or placeholder reported: '+m)
            for n, a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
                if '.' not in n: n='LindelofDisks.'+n
                ax={x.strip() for x in a.split(',') if x.strip()}
                if ax-ALLOWED: raise RuntimeError('Unexpected axioms '+n+': '+str(ax-ALLOWED))
                reports[n]=sorted(ax)
            for n in re.findall(r"'([^']+)' does not depend on any axioms",s): reports[n if '.' in n else 'LindelofDisks.'+n]=[]
            say('PASS: '+m)
        for m in local[:-2]: build(m,ROOT)
        for m in order: build(m,src)
        for m in local[-2:]: build(m,ROOT)
    if REQUIRED-reports.keys(): raise RuntimeError('Missing axiom reports: '+str(REQUIRED-reports.keys()))
    (ROOT/'axiom-audit.json').write_text(json.dumps(reports,indent=2,sort_keys=True)+'\n')
    say('PASS: 28 modules; statement-level TargetAudit and required axiom reports accepted.')

if __name__=='__main__':
    with (ROOT/'lean-check.log').open('w',encoding='utf-8') as log:
        try: main(log)
        except Exception as e:
            print('STOP:',e,flush=True); log.write('STOP: '+str(e)+'\n'); sys.exit(1)
