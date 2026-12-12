"""I26 source/prose contract and preservation controls; semantic review stays separate."""
import copy
import json
import runpy
from pathlib import Path
import unittest
from unittest.mock import patch
from verification.research import next_edition_concordance as n


class NextEditionConcordance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.statements,cls.crosswalk,cls.guide=n.inventory()

    def test_complete_manuscript_and_guide_include_historical_scope(self):
        self.assertEqual(self.crosswalk['manuscript_chapters'],37)
        self.assertEqual(self.crosswalk['historical_numbered_items'],147)
        self.assertEqual(len(self.crosswalk['retained_manuscript_body']),47)
        self.assertEqual(len(self.crosswalk['case_keys']),56)
        self.assertEqual(self.guide['retained_chapter_count'],46)
        self.assertEqual(self.guide['new_chapter_count'],8)
        self.assertGreater(self.crosswalk['candidate_numbered_items'],10)
        self.assertFalse(self.crosswalk['publication_approved'])
        self.assertTrue(all(not r['semantic_equivalence_certified'] for r in self.crosswalk['source_routes']))

    def test_historical_chapter_bytes_cannot_be_rewritten(self):
        original=Path.read_bytes
        selected=n.ROOT/n.PAPER/'sections/C03.tex'
        def read(path):
            value=original(path)
            return value+b'\nUnreviewed replacement\n' if path==selected else value
        with patch.object(Path,'read_bytes',read):
            with self.assertRaisesRegex(ValueError,'historical chapter'):
                n.inventory()

    def test_source_name_must_exist_for_new_candidate_route(self):
        original=Path.read_text
        selected=n.ROOT/n.PAPER/'sections/C32.tex'
        def read(path,*args,**kwargs):
            value=original(path,*args,**kwargs)
            return value.replace('{represented_measure_agreement}','{nonexistent_unconditional_theorem}') if path==selected else value
        with patch.object(Path,'read_text',read):
            with self.assertRaisesRegex(ValueError,'missing candidate source declaration'):
                n.inventory()

    def test_dangling_manuscript_reference_fails(self):
        original=Path.read_text;selected=n.ROOT/n.PAPER/'sections/C37.tex'
        def read(path,*args,**kwargs):
            value=original(path,*args,**kwargs)
            return value+'\n\\ref{not-a-valid-label}\n' if path==selected else value
        with patch.object(Path,'read_text',read):
            with self.assertRaisesRegex(ValueError,'unresolved_references'):
                n.inventory()

        # A zero-error summary cannot hide a missing or invalid link record.
        validate = runpy.run_path(str(n.ROOT/n.PAPER/'update_manifest.py'))['verified_link_count']
        for kind in ('manuscript', 'guide'):
            receipt = json.loads((n.ROOT/n.PAPER/'validation'/f'{kind}_pdf_audit.json').read_text())
            self.assertEqual(validate(receipt), len(receipt['links']))
        self.assertEqual(validate(dict(links=[], links_checked=0, invalid_link_count=0)), 0)
        for override in ({'links_checked': None}, {'links_checked': True}, {'links_checked': 0},
                         {'links': [{'valid': False}]}, {'links': [{}]}, {'invalid_link_count': 1}):
            audit = dict(links=[{'valid': True}], links_checked=1, invalid_link_count=0)
            audit.update(override)
            with self.subTest(override=override), self.assertRaisesRegex(ValueError, 'PDF link evidence'):
                validate(audit)

    def test_missing_full_guide_body_fails(self):
        original=Path.read_text;selected=n.ROOT/n.GUIDE/'README.md'
        def read(path,*args,**kwargs):
            value=original(path,*args,**kwargs)
            return value.replace('## A01. What Permansson is, and is not','## A01. Removed') if path==selected else value
        with patch.object(Path,'read_text',read):
            with self.assertRaisesRegex(ValueError,'complete retained guide'):
                n.inventory()

    def test_review_and_active_support_cannot_be_invented_in_catalog(self):
        expected=[self.statements,self.crosswalk,self.guide]
        locations=[n.ROOT/n.PAPER/'indices/statement_index.json',n.ROOT/n.PAPER/'indices/source_crosswalk.json',n.ROOT/n.GUIDE/'source_catalog.json']
        for field,value in [('publication_approved',True),('active_application_support_inferred',True),('independent_review',{'approved':True})]:
            original=Path.read_text;tampered=copy.deepcopy(self.crosswalk);tampered[field]=value
            def read(path,*args,**kwargs):
                if path in locations:
                    obj=tampered if path==locations[1] else expected[locations.index(path)]
                    return json.dumps(obj)
                return original(path,*args,**kwargs)
            with patch.object(Path,'read_text',read):
                with self.assertRaisesRegex(ValueError,'stale or promoted'):
                    n.validate_generated()


if __name__=='__main__':
    unittest.main()
