"""The documentation index and capability table stay in step with the code.

Every registered exact profile, its command and every Lean candidate family
appear in CAPABILITY_SCOPES.md, and every relative Markdown link in docs/
resolves to a file that exists.
"""
from __future__ import annotations
from pathlib import Path
import os
import re
import sys
import unittest

APP=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(APP/'src'))
from permansson_app.capabilities import registry
from permansson_app.proof.lean_candidates import families

DOCS=APP/'docs'
# A standalone application may have fewer than three parent directories.
REPO=APP.parents[2] if len(APP.parents)>2 else APP
# Documentation layout remains local; the source audit uses the receiver-selected checkout.
BRIDGE_REPO=Path(os.environ.get("PERMANSSON_SOURCE_ROOT", REPO)).resolve()

# Statements that were true of earlier rounds and are now false. They must not
# come back into any current document (QA-01, DOC-08).
STALE=('no lean bridge has been compiled','no new lean correspondence theorem',
       'without** a new application-to-lean','without a new application-to-lean',
       'no lean replay or certified','no current-source pinned-lean compilation',
       'pending: a genuine `permanssonresearch/applicationbridge/`','lean correspondence proof, independent',
       'no data-to-lean proof replay','finite lp correspondence to canonical lean theorems remains unsupported',
       'proof correspondence to canonical lean statements is still unimplemented',
       'no lean correspondence module','pinned lean replay have not been qualified',
       'lean correspondence for the other numeric profiles','numeric-only permansson c10/c11',
       'does **not** implement the 19-engine / 17-lean-bridge')


class DocsRegistryTests(unittest.TestCase):
    def test_capability_scopes_lists_every_profile_command_and_family(self):
        text=(DOCS/'CAPABILITY_SCOPES.md').read_text(encoding='utf-8')
        data=registry()
        for name,entry in data['exact_profiles'].items():
            with self.subTest(profile=name):
                row=next((line for line in text.splitlines() if line.startswith(f'| `{name}` |')),None)
                self.assertIsNotNone(row,name)
                self.assertIn(f"`{entry['cli']}`",row)
                self.assertIn(entry['checker'].replace('permansson_app.',''),row)
        for name in data['capabilities']:
            self.assertIn(f'`{name}`',text)
        for family in families():
            with self.subTest(family=family):
                self.assertIn(f'`{family}` ([doc]',text)

    def test_every_doc_is_indexed_and_relative_links_resolve(self):
        index=(DOCS/'README.md').read_text(encoding='utf-8')
        for doc in sorted(DOCS.glob('*.md')):
            if doc.name!='README.md':
                self.assertIn(f'({doc.name})',index,doc.name)
        for doc in [APP/'README.md',*sorted(DOCS.glob('*.md'))]:
            for target in re.findall(r'\]\(([^)#:]+\.md)\)',doc.read_text(encoding='utf-8')):
                with self.subTest(doc=doc.name,target=target):
                    resolved=(doc.parent/target).resolve()
                    # The installed-distribution test runs this suite in a copy of
                    # the application alone, so a link out of it would dangle there.
                    self.assertTrue(resolved.is_relative_to(APP.resolve()),target)
                    self.assertTrue(resolved.is_file())

    def test_retracted_status_statements_do_not_return(self):
        for doc in [APP/'README.md',*sorted(DOCS.glob('*.md'))]:
            text=' '.join(doc.read_text(encoding='utf-8').lower().split())
            for phrase in STALE:
                with self.subTest(doc=doc.name,phrase=phrase):
                    self.assertNotIn(phrase,text)

    def test_report_gate_states_are_documented(self):
        """CI-04: every explicit gate state an actual report carries is listed in the evidence guide."""
        from permansson_app.report import DIMENSIONS,numeric_application_report
        report=numeric_application_report(capability='c',model_semantic_identity={},
                                          computation_receipt={},independent_check={'status':'PASS'})
        text=(DOCS/'EVIDENCE_AND_RECEIPTS.md').read_text(encoding='utf-8')
        states={k:v for k,v in report.items() if type(v) is str and (v.startswith('NOT_') or v=='NUMERIC_ONLY')}
        self.assertEqual(set(states),{'mathematical_implementation','kernel_checked_proof',
                                      'independent_mathematical_certification','application_release_acceptance',
                                      'empirical_identification','publication_approval'})
        for field,value in states.items():
            with self.subTest(field=field):
                self.assertIn(f'| `{field}` | `{value}` |',text)
        self.assertIs(report['scientific_claims_verified'],False)
        self.assertIn('| `scientific_claims_verified` | `false` |',text)
        self.assertEqual(report['scientific_certificate_dimensions'],{d:None for d in DIMENSIONS})
        for dimension in DIMENSIONS:
            self.assertIn(f'`{dimension}`',text)

    def test_every_profile_appears_in_the_acceptance_status(self):
        text=(DOCS/'ACCEPTANCE_STATUS.md').read_text(encoding='utf-8')
        for name in registry()['exact_profiles']:
            base=name.removesuffix('.numeric.v1').removesuffix('.v1')
            with self.subTest(profile=name):
                self.assertIn(f'`{base}`',text)

    @unittest.skipUnless((BRIDGE_REPO/'PermanssonResearch/ApplicationBridge').is_dir(),'needs the repository checkout')
    def test_every_bridge_module_is_documented(self):
        corpus=' '.join(doc.read_text(encoding='utf-8') for doc in DOCS.glob('*.md'))
        for module in sorted((BRIDGE_REPO/'PermanssonResearch/ApplicationBridge').glob('*.lean')):
            with self.subTest(module=module.stem):
                self.assertIn(f'`{module.stem}`',corpus)


if __name__=='__main__':
    unittest.main()
