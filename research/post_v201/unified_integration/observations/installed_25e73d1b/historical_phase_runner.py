import sys,json,pathlib,concurrent.futures,traceback
sys.path.insert(0,'/workspace/scratch/a09d0a56eafd/PermanssonLean')
from verification.research import unified_installed_qualification as q
base=pathlib.Path('/tmp/permansson-artifact-observation-25e73d1b')
out=base/'historical';out.mkdir()
repo=pathlib.Path('/workspace/scratch/9f5573ad521c/anchors/pr155')
builder=pathlib.Path('/tmp/permansson-validation312-a09d0a56eafd/bin/python')
wheelhouse=pathlib.Path('/tmp/permansson-wheelhouse-a09d0a56eafd')
env={k:v for k,v in q.safe_environment(wheelhouse,repo).items() if not k.startswith('GITHUB_')}
report={'format':'Permansson.PartialArtifactObservation.v2','status':'PARTIAL_ARTIFACT_OBSERVATION','source':q.source_identity(repo,q.ANCHOR,q.ANCHOR_TREE,historical=True),'historical_generalized_full_gate':'NOT_EXECUTED','receiving_lean':'NOT_EXECUTED','release_authorized':False,'phases':{}}
def save(): (out/'observation.json').write_text(json.dumps(report,indent=2)+'\n')
save()
for label in ['one','two']:
 name='build_'+label;log=out/(name+'.log')
 try:
  q.run_bounded([builder,'-B',repo/q.APP_REL/'scripts/build_distributions.py','--output',out/'build'/label,'--python',builder],cwd=repo,env=env,timeout=1200,log=log)
  report['phases'][name]={'status':'PASS','result':q.decode((out/'build'/label/'distributions.json').read_bytes()),'log_sha256':q.digest(log)}
 except Exception as e:
  report['phases'][name]={'status':'FAIL','error':str(e),'log_sha256':q.digest(log) if log.exists() else None}
 save(); print(name,report['phases'][name]['status'],flush=True)
if all(report['phases'][k]['status']=='PASS' for k in ['build_one','build_two']):
 def installed(item):
  platform,python=item;log=out/(platform+'.log')
  command=[python,'-B',repo/'verification/application_successor/check_installed_package.py','--repo',repo,'--build',out/'build','--output',out/platform]
  try:
   q.run_bounded(command,cwd=repo,env=env,timeout=7200,log=log);error=None
  except Exception as e:error=str(e)
  result={'status':'PASS' if error is None else 'FAIL','command':[str(x) for x in command],'log_sha256':q.digest(log),'error':error}
  for filename in ['qualification.json','results.json']:
   p=out/platform/filename
   if p.is_file():result[filename]={'sha256':q.digest(p),'report':q.decode(p.read_bytes())}
  return platform,result
 with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
  for platform,result in pool.map(installed,[('linux-cpython-3.12',str(builder)),('linux-cpython-3.13','/usr/bin/python3.13')]):
   report['phases'][platform]=result;save();print(platform,result['status'],flush=True)
report['source_after']=q.source_identity(repo,q.ANCHOR,q.ANCHOR_TREE,historical=True);save()
