
import json,sys,unittest
from pathlib import Path
tests,out,mode,package_root,expected_prefix=sys.argv[1:]
if mode == 'source': sys.path.insert(0,package_root)
import permansson_app
loader=unittest.TestLoader(); suite=loader.discover(tests,top_level_dir=tests)
def flatten(suite):
    for item in suite:
        if isinstance(item,unittest.TestSuite): yield from flatten(item)
        else: yield item
all_tests=list(flatten(suite)); ids=[t.id() for t in all_tests]
excluded={'test_packaging_metadata.PackagingMetadataTests.test_version_and_description_do_not_overstate'} if mode=='installed' else set()
assert len(ids)==len(set(ids)) and excluded<=set(ids)
outcomes={}
class Recorder(unittest.TextTestResult):
    def addSuccess(self,test): super().addSuccess(test); outcomes[test.id()]='PASS'
    def addFailure(self,test,err): super().addFailure(test,err); outcomes[test.id()]='FAIL'
    def addError(self,test,err): super().addError(test,err); outcomes[test.id()]='ERROR'
    def addSkip(self,test,reason): super().addSkip(test,reason); outcomes[test.id()]='SKIPPED'
    def addExpectedFailure(self,test,err): super().addExpectedFailure(test,err); outcomes[test.id()]='FAIL'
    def addUnexpectedSuccess(self,test): super().addUnexpectedSuccess(test); outcomes[test.id()]='FAIL'
    def addSubTest(self,test,subtest,err):
        super().addSubTest(test,subtest,err)
        if err is not None: outcomes[test.id()]='FAIL'
run=unittest.TestSuite(t for t in all_tests if t.id() not in excluded)
result=unittest.TextTestRunner(stream=sys.stderr,resultclass=Recorder,verbosity=0).run(run)
origins={n:str(Path(m.__file__).resolve()) for n,m in list(sys.modules.items())
         if (n=='permansson_app' or n.startswith('permansson_app.')) and getattr(m,'__file__',None)}
assert all(Path(p).is_relative_to(Path(expected_prefix).resolve()) for p in origins.values()),origins
data={'discovered':ids,'excluded':sorted(excluded),'ran':result.testsRun,
      'loader_errors':[str(e)[:400] for e in loader.errors],'outcomes':outcomes,'package_origins':origins}
Path(out).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
assert not loader.errors and result.testsRun==len(ids)-len(excluded) and set(outcomes)==set(ids)-excluded
assert result.wasSuccessful()
