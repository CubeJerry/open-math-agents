#!/usr/bin/env python3
"""Fresh source-only replay of the signed lower bound and height patching."""
from pathlib import Path
import os,subprocess,tempfile,shutil,hashlib,json,re,time,datetime,argparse

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--fc',type=Path,required=True);ap.add_argument('--lean',type=Path,required=True);args=ap.parse_args()
    source=args.source.resolve();fc=args.fc.resolve();lean=args.lean.resolve()
    order=json.loads((source/'dependency-order.json').read_text())
    def cmd(c,cwd):return subprocess.check_output(c,cwd=cwd,text=True).strip()
    assert cmd(['git','rev-parse','HEAD'],fc)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert cmd(['git','rev-parse','HEAD'],fc/'.lake/packages/mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
    assert (fc/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
    version=cmd([str(lean),'--version'],fc);assert 'version 4.33.1,' in version
    expected={x['module']:x['sha256']for x in order['source_files']};expected[order['additional_pinned_source']['module']]=order['additional_pinned_source']['sha256']
    build=Path(tempfile.mkdtemp(prefix='erdos142-round3-replay-',dir='/tmp'));print('BUILD',build,flush=True)
    for module in order['full_module_order']:
        rel=Path(module.replace('.','/')+'.lean');src=source/'standalone'/rel;assert sha(src)==expected[module],module
        dst=build/rel;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
    paths=[build,*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean')),lean.parent.parent/'lib/lean']
    env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,paths))
    report={'status':'running','started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':version,'formal_conjectures_commit':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','mathlib_commit':'0df444a360eaa60ab8c11dca51a86af692955474','build_directory':str(build),'modules':[]};start=time.monotonic()
    allowed={'propext','Classical.choice','Quot.sound'}
    for module in order['full_module_order']:
        rel=Path(module.replace('.','/'));file=build/rel.with_suffix('.lean');text=file.read_text()
        required=re.findall(r'^#print axioms\s+(\S+)',text,re.M)
        t=time.monotonic();p=subprocess.run([str(lean),'-j1','-DwarningAsError=true','-o',str(rel)+'.olean',str(rel)+'.lean'],cwd=build,env=env,text=True,capture_output=True,timeout=300)
        log=p.stdout+p.stderr;(build/(module+'.log')).write_text(log)
        audits={n:[a.strip()for a in ax.split(',')if a.strip()]for n,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",log,re.S)}
        for n in re.findall(r"'([^']+)' does not depend on any axioms",log):audits[n]=[]
        errors=[]
        if p.returncode:errors.append('compiler failure')
        for req in required:
            if not any(n==req or n.endswith('.'+req)for n in audits):errors.append('missing audit '+req)
        for n,ax in audits.items():
            if not set(ax)<=allowed:errors.append('disallowed axioms '+n)
        report['modules'].append({'module':module,'source_sha256':sha(file),'exit_code':p.returncode,'seconds':round(time.monotonic()-t,3),'axiom_audits':audits,'errors':errors})
        report['status']='failed'if errors else'running';report['elapsed_seconds']=round(time.monotonic()-start,3)
        (build/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
        print(('FAIL'if errors else'PASS'),module,'seconds',round(time.monotonic()-t,2),flush=True)
        if errors:print(log,flush=True);raise SystemExit(str(errors))
    report['status']='passed';report['finished_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();(build/'verification.json').write_text(json.dumps(report,indent=2)+'\n');print('ALL PASSED',build/'verification.json',flush=True)
if __name__=='__main__':main()
