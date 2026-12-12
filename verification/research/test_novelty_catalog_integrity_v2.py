"""Adversarial semantic bookkeeping controls for I25, not novelty acceptance."""
import copy
import unittest
from verification.research import novelty_catalog_v2 as n


class NoveltyCatalogIntegrityV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = n.build_catalog()
        cls.literature = n.strict_json((n.ROOT / n.NOVELTY / 'literature_register.v2.json').read_bytes())
        cls.crosswalk = n.build_crosswalk(cls.catalog, cls.literature)

    def test_literal147_kinds_and_separate24_56_are_preserved(self):
        self.assertEqual(self.catalog['inventory_counts']['paper_v2_0_1'], 147)
        self.assertEqual(self.catalog['paper_kind_counts']['theorem'], 51)
        self.assertEqual(self.catalog['paper_kind_counts']['definition'], 15)
        self.assertEqual(self.catalog['inventory_counts']['core_interpretation_v1_1_1'], 24)
        self.assertEqual(self.catalog['inventory_counts']['case_claim'], 56)
        self.assertEqual(len(self.catalog['historical_reconciliations']), 9)
        self.assertEqual(sum(r['status'].startswith('OPEN') for r in self.catalog['historical_reconciliations']), 8)
        n.validate_crosswalk(self.crosswalk, self.catalog, self.literature)

    def test_definition_cannot_be_relabelled_a_theorem(self):
        bad = copy.deepcopy(self.crosswalk)
        row = next(r for r in bad['rows'] if r['literal_kind'] == 'definition')
        row['literal_kind'] = 'theorem'
        with self.assertRaisesRegex(ValueError, 'literal kind'):
            n.validate_crosswalk(bad, self.catalog, self.literature)

    def test_new_written_statements_are_not_lost_inside_lean_inventory(self):
        new = [r for r in self.catalog['rows'] if r['namespace']=='paper_candidate']
        self.assertEqual(len(new),18)
        self.assertEqual(self.catalog['inventory_counts']['paper_candidate'],18)
        self.assertTrue(all(r['literal_statement_tex'] and not r['novelty_accepted'] for r in new))
        self.assertIn('paper_candidate/ex:C33-state-mark',{r['id'] for r in new})
        self.assertTrue({'paper_candidate/prop:C34-holding', 'paper_candidate/prop:C35-countable'} <= {r['id'] for r in new})
        self.assertEqual(self.catalog['inventory_counts']['paper_v2_0_1'],147)

    def test_duplicate_replacement_cannot_hide_missing_statement(self):
        bad = copy.deepcopy(self.crosswalk)
        bad['rows'][1] = copy.deepcopy(bad['rows'][0])
        with self.assertRaisesRegex(ValueError, 'omissions'):
            n.validate_crosswalk(bad, self.catalog, self.literature)

    def test_changed_assumptions_break_literal_binding(self):
        bad = copy.deepcopy(self.catalog)
        bad['rows'][0]['literal_statement_tex'] += '\nThe conclusion holds with no hypotheses.'
        with self.assertRaisesRegex(ValueError, 'catalog binding'):
            n.validate_crosswalk(self.crosswalk, bad, self.literature)

    def test_bibliographic_discovery_does_not_count_as_full_text(self):
        lit = copy.deepcopy(self.literature)
        next(s for s in lit['sources'] if s['id'] == 'L09')['review_status'] = 'DISCOVERY_ONLY'
        bad = copy.deepcopy(self.crosswalk)
        bad['literature_sha256'] = n.sha256(n.canonical(lit))
        with self.assertRaisesRegex(ValueError, 'bibliographic discovery'):
            n.validate_crosswalk(bad, self.catalog, lit)

    def test_unreviewed_priority_and_unknown_classes_fail(self):
        for field, value in [('priority_accepted', True), ('classification', 'NOVEL_THEOREM')]:
            bad = copy.deepcopy(self.crosswalk)
            bad['rows'][0][field] = value
            with self.assertRaises(ValueError):
                n.validate_crosswalk(bad, self.catalog, self.literature)

        # A summary can erase open comparisons even when every literal ID,
        # source digest and classification remains unchanged.
        for change in ('totals', 'fractional_type', 'status', 'row_status', 'boundary'):
            with self.subTest(change=change):
                bad = copy.deepcopy(self.crosswalk)
                if change == 'totals':
                    bad.update(open_comparison_rows=0, targeted_comparison_rows=len(bad['rows']))
                elif change == 'fractional_type':
                    bad['open_comparison_rows'] = float(bad['open_comparison_rows'])
                elif change == 'status':
                    bad['status'] = 'ALL_COMPARISONS_COMPLETED'
                elif change == 'row_status':
                    targeted = next(r for r in bad['rows'] if r['comparison_id'])
                    targeted['comparison_status'] = 'OPEN_STATEMENT_SPECIFIC_COMPARISON'
                else:
                    bad['rows'][0]['boundary'] = 'No review needed.'
                with self.assertRaisesRegex(ValueError, 'comparison reconstruction'):
                    n.validate_crosswalk(bad, self.catalog, self.literature)

    def test_known_substrate_cannot_be_promoted_by_a_new_class_label(self):
        bad = copy.deepcopy(self.crosswalk)
        row = next(r for r in bad['rows'] if r['comparison_id'] == 'belief_control')
        row['classification'] = 'FRAMEWORK_SPECIFIC_RESULT_CANDIDATE'
        with self.assertRaisesRegex(ValueError, 'relabelled'):
            n.validate_crosswalk(bad, self.catalog, self.literature)

    def test_every_case_stays_distinct_from_theorem_assessment(self):
        case_rows = [r for r in self.crosswalk['rows'] if r['statement_id'].startswith('case_claim/')]
        self.assertEqual(len(case_rows), 56)
        self.assertTrue(all(r['literal_kind'] == 'certification_case' for r in case_rows))
        self.assertTrue(all(r['comparison_status'] == 'OPEN_STATEMENT_SPECIFIC_COMPARISON' for r in case_rows))
        self.assertIn('case_claim/original_45/D-08', {r['statement_id'] for r in case_rows})
        self.assertIn('case_claim/later_11/D8', {r['statement_id'] for r in case_rows})


if __name__ == '__main__':
    unittest.main()
