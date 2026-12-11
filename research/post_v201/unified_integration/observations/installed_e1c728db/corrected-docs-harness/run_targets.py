import pathlib,sys,json,concurrent.futures
sys.path.insert(0,'/workspace/scratch/a09d0a56eafd/PermanssonLean')
from verification.research import unified_installed_qualification as q
base=pathlib.Path('/tmp/permansson-artifact-observation-e1c728db');work=base/'corrected-docs-harness'
def run(minor):
 vpy=base/f'candidate/builder_wheel/linux-x86_64-cpython-{minor}/venv/bin/python'
 log=work/f'python{minor}.log';out=work/f'python{minor}.json'
 try:
  q.run_bounded([vpy,'-I','-B',work/'target_runner.py',out],cwd=work,
   env=q.safe_environment(source_root=base/'source'),timeout=180,log=log);error=None
 except Exception as e:error=str(e)
 return {'minor':minor,'error':error,'log_sha256':q.digest(log),'result_sha256':q.digest(out) if out.exists() else None}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:rows=list(pool.map(run,['3.12','3.13']))
(work/'summary.json').write_text(json.dumps(rows,indent=2)+'\n');print(rows)
