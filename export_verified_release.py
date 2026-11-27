#!/usr/bin/env python3
"""Export actual local source bytes over a release template; no Lean rebuild."""
import hashlib, json, sys, zipfile, re
from pathlib import Path
ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
TEMPLATE=Path(sys.argv[1]).expanduser().resolve() if len(sys.argv)>1 else HERE/'RH_to_Lindelof_Lean_v7.zip'
OUTPUT=HERE/'RH_to_Lindelof_Lean_v7_EXACT.zip'
PIN='e9906138410f8f76ca66b9bc252d0993f3ee348c'
MATHLIB='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
def sha(b): return hashlib.sha256(b).hexdigest()

def main():
    with zipfile.ZipFile(TEMPLATE) as z:
        data={n:z.read(n) for n in z.namelist() if not n.endswith('/')}
    modules=json.loads(data['proof_modules.json'])
    core=ROOT/'VerifiedModules'; port=ROOT/'PNTOuterPort'; src=port/'src'; compiled=port/'compiled'
    local={}
    for m in modules:
        obj=(core if m not in modules[-2:] else compiled)/(m+'.olean')
        if not obj.is_file(): raise RuntimeError('Missing locally compiled module: '+str(obj))
        name=m+'.lean'; data[name]=(ROOT/name).read_bytes(); local[name]=sha(data[name])
    for name in ('lean-toolchain','lakefile.toml','lake-manifest.json'):
        data[name]=(ROOT/name).read_bytes(); local[name]=sha(data[name])
    if data['lean-toolchain'].decode().strip()!='leanprover/lean4:v4.37.0-rc1': raise RuntimeError('Unexpected toolchain')
    if not any(p.get('name')=='mathlib' and p.get('rev')==MATHLIB for p in json.loads(data['lake-manifest.json'])['packages']): raise RuntimeError('Unexpected Mathlib revision')
    upstream={}
    for p in sorted(src.rglob('*.lean')):
        name=p.relative_to(src).as_posix()
        if not (compiled/Path(name).with_suffix('.olean')).is_file(): raise RuntimeError('Missing upstream compiled module: '+name)
        upstream[name]=sha(p.read_bytes())
    if len(upstream)!=14: raise RuntimeError('Expected 14 upstream sources, found '+str(len(upstream)))
    data['local_source_hashes.json']=(json.dumps(local,indent=2,sort_keys=True)+'\n').encode()
    data['pnt_source_hashes.json']=(json.dumps(upstream,indent=2,sort_keys=True)+'\n').encode()
    data['RELEASE_STATUS.md']=b'# Exact local source snapshot\n\nThe exporter copied the actual source files and Lake manifest from the user\'s local project, recorded SHA-256 hashes of all 14 upstream modules, and checked that the corresponding compiled objects exist. It did not recompile the sources or prove that the objects match the current bytes. See the supplied user-reported audit and run verify_release.py for an independent clean rebuild. This is the conditional RH-to-Lindelof implication only.\n'
    log=port/'port.log'
    if log.is_file():
        s=log.read_text(encoding='utf-8',errors='replace')
        # Store only relevant lines, without local absolute paths.
        kept=[l for l in s.splitlines() if l.startswith(('PNT+ pinned commit:','Project toolchain:','PASS: ','REUSE ','\'LindelofDisks.','theorem LindelofDisks.'))]
        data['LOCAL_PORT_AUDIT.txt']=('\n'.join(kept)+'\n').encode()
    data.pop('SHA256SUMS.txt',None)
    data['SHA256SUMS.txt']=(''.join(f'{sha(b)}  {n}\n' for n,b in sorted(data.items()))).encode()
    with zipfile.ZipFile(OUTPUT,'w',zipfile.ZIP_DEFLATED) as z:
        for n,b in sorted(data.items()): z.writestr(n,b)
    print('EXACT SOURCE SNAPSHOT:',OUTPUT)
    print('SHA256:',sha(OUTPUT.read_bytes()))
    print('14 local source modules and 14 pinned upstream hashes recorded. No rebuild performed.')

if __name__=='__main__':
    try: main()
    except Exception as e: print('STOP:',e); sys.exit(1)
