import json,sys,unittest
from pathlib import Path
work=Path(__file__).parent
sys.path.insert(0,str(work/'application/tests'))
ids=['test_root_portability.RootPortabilityTests.'+method for method in [
 'test_shallow_standalone_modules_and_cli','test_shallow_explicit_source_root_modules_and_cli',
 'test_empty_source_root_still_resolves_to_working_directory','test_repository_layout_keeps_original_default_root']]
ids.append('test_docs_registry.DocsRegistryTests.test_every_bridge_module_is_documented')
loader=unittest.TestLoader();suite=loader.loadTestsFromNames(ids);outcomes={}
class Recorder(unittest.TextTestResult):
 def addSuccess(self,test):super().addSuccess(test);outcomes[test.id()]='PASS'
 def addFailure(self,test,error):super().addFailure(test,error);outcomes[test.id()]='FAIL'
 def addError(self,test,error):super().addError(test,error);outcomes[test.id()]='ERROR'
 def addSkip(self,test,reason):super().addSkip(test,reason);outcomes[test.id()]='SKIPPED'
result=unittest.TextTestRunner(resultclass=Recorder,verbosity=2).run(suite)
origins={name:str(Path(module.__file__).resolve()) for name,module in sys.modules.items() if
 (name=='permansson_app' or name.startswith('permansson_app.')) and getattr(module,'__file__',None)}
import permansson_app
record={'status':'PARTIAL_CORRECTED_HARNESS_OBSERVATION','python':sys.version,'prefix':sys.prefix,
 'ran':result.testsRun,'outcomes':outcomes,'loader_errors':loader.errors,'package_origins':origins,
 'all_package_imports_inside_venv':all(Path(p).is_relative_to(Path(sys.prefix).resolve()) for p in origins.values()),
 'package_version':permansson_app.__version__,'independent_acceptance':False,'release_authorized':False}
Path(sys.argv[1]).write_text(json.dumps(record,indent=2)+'\n')
assert set(outcomes)==set(ids) and all(v=='PASS' for v in outcomes.values()) and result.wasSuccessful()
assert record['all_package_imports_inside_venv']
