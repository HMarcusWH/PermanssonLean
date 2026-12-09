"""I04 contract tests; these do not execute or qualify foreign Lean."""
import copy
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from verification.research.xcomp import replay_v2 as replay
from verification.research.xcomp import closure_audit_v2 as audit


def digest(s):
    return sha256(s.encode() if isinstance(s,str) else s).hexdigest()


def policies():
    return [audit.read_json(replay.DIR/n) for n in ("provider_replay_matrix.v2.json","toolchain_matrix.v2.json","source_inventory.v2.json")]


class ReplayV2Tests(unittest.TestCase):
    def test_selected_registry(self):
        self.assertEqual(len(replay.validate_selection(*policies())["operations"]),5)

    def test_historical_roles_not_interchangeable(self):
        for op, role in (("signed-gram","ZG"),("opica","P"),("ffbbp","FH")):
            m,t,i=policies();m['operations'][op]['roots']['source']['role']=role
            with self.assertRaises(ValueError):replay.validate_selection(m,t,i)

    def test_no_new_authority(self):
        for key in ('new_ffbbp_theorem_admission','redistribution_authorized','production_activation'):
            m,t,i=policies();m[key]=True
            with self.assertRaises(ValueError):replay.validate_selection(m,t,i)

    def test_strict_ffbbp_and_version(self):
        m,t,i=policies();t['profiles']['ffbbp']['allowed_axioms']=['propext']
        with self.assertRaises(ValueError):replay.validate_selection(m,t,i)
        m,t,i=policies();t['profiles']['opica']['lean']='leanprover/lean4:v4.33.0-rc2'
        with self.assertRaises(ValueError):replay.validate_selection(m,t,i)

    def test_fresh_disjoint_roots(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);a=root/'a';b=root/'b';a.mkdir();b.mkdir();out=root/'out'
            self.assertEqual(replay.separate_roots({'source':a},b,out),{'source':a})
            with self.assertRaises(ValueError):replay.separate_roots({'source':a},a,out)
            with self.assertRaises(ValueError):replay.separate_roots({'source':a},b,a/'out')
            out.mkdir()
            with self.assertRaises(ValueError):replay.separate_roots({'source':a},b,out)

    def test_manifest_and_binary_exactness(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp);source=p/'source';prefix=p/'toolchain';source.mkdir();(prefix/'bin').mkdir(parents=True)
            (source/'lean-toolchain').write_text(replay.VERSIONS['opica']+'\n');(source/'lake-manifest.json').write_bytes(b'lock')
            (prefix/'bin/lean').write_bytes(b'compiler');(prefix/'bin/lake').write_bytes(b'lake')
            profile={'toolchain':replay.VERSIONS['opica'],'lock_sha256':digest(b'lock'),'linux_x86_64_version':'selected banner','linux_x86_64_binaries':{'bin/lean':digest(b'compiler'),'bin/lake':digest(b'lake')}}
            self.assertEqual(replay.validate_toolchain(prefix,source,profile),'selected banner')
            (source/'lake-manifest.json').write_bytes(b'different lock')
            with self.assertRaises(ValueError):replay.validate_toolchain(prefix,source,profile)
            (source/'lake-manifest.json').write_bytes(b'lock');(prefix/'bin/lean').write_bytes(b'other version')
            with self.assertRaises(ValueError):replay.validate_toolchain(prefix,source,profile)
            (prefix/'bin/lean').unlink()
            with self.assertRaises(ValueError):replay.validate_toolchain(prefix,source,profile)

    def test_actual_inventory_and_duplicate_json(self):
        self.assertEqual(audit.parse_inventory('XCOMP_MODULES ["Lean","Mathlib.Data"]\n'),['Lean','Mathlib.Data'])
        for raw in ('', 'XCOMP_MODULES ["A","A"]', 'XCOMP_MODULES ["../A"]', 'XCOMP_MODULES ["A"]\nXCOMP_MODULES ["B"]'):
            with self.assertRaises(ValueError):audit.parse_inventory(raw)
        with self.assertRaises(ValueError):audit.strict_json('{"a":1,"a":2}')

    def test_resolved_object_bytes_and_shadow(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);fresh=root/'fresh';pkg=root/'pkg';(fresh/'FFBBP').mkdir(parents=True);(pkg/'FFBBP').mkdir(parents=True)
            obj=fresh/'FFBBP/A.olean';obj.write_bytes(b'object');(fresh/'FFBBP/A.olean.private').write_bytes(b'private')
            rows={'FFBBP.A':{'root':'fresh','path':'FFBBP/A','files':{'.olean':digest(b'object'),'.olean.private':digest(b'private')}}}
            roots={'fresh':fresh,'pkg':pkg};self.assertEqual(audit.verify_objects(['FFBBP.A'],rows,roots,('FFBBP.',)),rows)
            with self.assertRaises(ValueError):audit.verify_objects(['FFBBP.A','Lean'],rows,roots)
            (pkg/'FFBBP/A.olean').write_bytes(b'shadow')
            with self.assertRaises(ValueError):audit.verify_objects(['FFBBP.A'],rows,roots)
            (pkg/'FFBBP/A.olean').unlink();obj.write_bytes(b'wrong version')
            with self.assertRaises(ValueError):audit.verify_objects(['FFBBP.A'],rows,roots)
            obj.unlink();(pkg/'FFBBP/A.olean').write_bytes(b'object')
            with self.assertRaises(ValueError):audit.verify_objects(['FFBBP.A'],rows,roots,('FFBBP.',))

    def test_reject_symlink_and_nested_roots(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);fresh=root/'fresh';nested=fresh/'nested';nested.mkdir(parents=True);(root/'outside').write_bytes(b'o')
            (fresh/'A.olean').symlink_to(root/'outside')
            row={'A':{'root':'fresh','path':'A','files':{'.olean':digest(b'o')}}}
            with self.assertRaises(ValueError):audit.verify_objects(['A'],row,{'fresh':fresh})
            with self.assertRaises(ValueError):audit.verify_objects(['A'],row,{'fresh':fresh,'pkg':nested})

    def test_exact_proposition_and_axioms(self):
        row={'name':'X.thm','type':'type','proof':'proof','universes':['u'],'axioms':[]}
        expected={'declaration':'X.thm','type_sha256':digest('type'),'proof_sha256':digest('proof'),'universes':['u'],'axioms':[]}
        self.assertEqual(audit.verify_exports('ffbbp',[row],[expected],[])[0]['axioms'],[])
        for field,value in [('type','other'),('proof','other'),('axioms',['propext']),('universes',[]),('name','Y.thm')]:
            with self.assertRaises(ValueError):audit.verify_exports('ffbbp',[{**row,field:value}],[expected],[])
        with self.assertRaises(ValueError):audit.verify_exports('ffbbp',[row],[expected],['propext'])
        with self.assertRaises(ValueError):audit.verify_exports('ffbbp',[row,row],[expected,expected],[])
        self.assertIsNone(audit.verify_exports('opica',[{k:v for k,v in row.items() if k!='universes'}],[{k:v for k,v in expected.items() if k!='universes'}],audit.STANDARD)[0]['universes'])

    def test_raw_log_and_exit_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp);exe=p/'lean';exe.write_bytes(b'fixture');(p/'audit.stdout').write_bytes(b'fresh');(p/'audit.stderr').write_bytes(b'')
            rec={'argv':[str(exe),'--version'],'cwd':str(p),'status':0,'max_seconds':2,'stdout_sha256':digest(b'fresh'),'stderr_sha256':digest(b'')}
            f=p/'audit.command.json';f.write_text(json.dumps(rec));self.assertEqual(audit.verify_command(p,'audit',exe),rec)
            (p/'audit.stdout').write_bytes(b'stale')
            with self.assertRaises(ValueError):audit.verify_command(p,'audit',exe)
            (p/'audit.stdout').write_bytes(b'fresh');f.write_text(json.dumps({**rec,'status':127}))
            with self.assertRaises(ValueError):audit.verify_command(p,'audit',exe)
            with self.assertRaises(ValueError):audit.verify_command(p,'../audit',exe)

    def test_conditional_native_receipt_not_closed(self):
        x={'format':'conditional','status':'conditional','goalSha256':'g','proofSha256':'p','registrySha256':'r','policySha256':'s','usedAntecedentIndices':[0,1]}
        p={'provenance':{'v1':{'commit':'a','tree':'b'},'v2':{'commit':'c','tree':'d'}},'conditional':x,'conditional_binding':{'used':{'a':'digest'}}}
        ref={'provenance':p['provenance'],'typed_receipts':{'conditional':{**x,'used_antecedents':[0,1]}},'conditional_used':{'a':'digest'}}
        self.assertEqual(replay.check_native_receipts(p,ref)['native_receipts'],1)
        q=copy.deepcopy(p);q['conditional']['usedAntecedentIndices']=[]
        with self.assertRaises(ValueError):replay.check_native_receipts(q,ref)
