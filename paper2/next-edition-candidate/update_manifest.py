#!/usr/bin/env python3
"""Bind the review PDFs and their actual evidence to current generated catalogs.

Run after novelty_catalog_v2 and next_edition_concordance regeneration. This
never promotes publication, mathematical acceptance or provider qualification.
If rendered inputs changed, rebuild and inspect the PDFs before updating this
manifest. Existing build receipts and layout evidence must agree exactly.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT / 'paper2/next-edition-candidate'
VALIDATION = PAPER / 'validation'
TARGET = ROOT / 'research/post_v201/unified_integration/publication_candidate.v2.json'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def binding(path):
    return {'path':path.relative_to(ROOT).as_posix(),
            'sha256':digest(path), 'bytes':path.stat().st_size}


def verified_link_count(audit):
    links = audit.get('links')
    count = audit.get('links_checked')
    invalid = audit.get('invalid_link_count')
    if (not isinstance(links, list) or type(count) is not int or count != len(links)
            or type(invalid) is not int or invalid != 0
            or any(not isinstance(link, dict) or link.get('valid') is not True for link in links)):
        raise ValueError('Missing, inconsistent or invalid PDF link evidence')
    return count


def make_manifest():
    catalog = read(ROOT/'research/novelty/statement_catalog.v2.json')
    novelty = read(ROOT/'research/novelty/theorem_crosswalk.v2.json')
    source = read(PAPER/'indices/source_crosswalk.json')
    guide = read(ROOT/'docs/reference/next-edition-candidate/source_catalog.json')
    visual = read(VALIDATION/'visual_review.json')
    for pin in catalog['historical_pins']:
        if digest(ROOT/pin['path']) != pin['sha256']:
            raise ValueError('Retained original changed: ' + pin['path'])
    artifacts = []
    for kind, path in [
        ('manuscript',PAPER/'Permansson_Unified_Integration_Manuscript_Candidate_2026-12-09.pdf'),
        ('guide',ROOT/'docs/reference/next-edition-candidate/Permansson_Unified_Integration_Reference_Candidate_2026-12-09.pdf')]:
        receipt = read(VALIDATION/(kind+'_build_receipt.json'))
        audit = read(VALIDATION/(kind+'_pdf_audit.json'))
        identity = digest(path)
        attempts = receipt['results']
        if len(attempts) != 2 or any(x['pdf_sha256'] != identity for x in attempts):
            raise ValueError('Two actual clean builds must bind the delivered PDF')
        if receipt['build_script_sha256'] != digest(PAPER/'build_publication.py'):
            raise ValueError('Build script changed after execution')
        for attempt in attempts:
            if not attempt['clean_directory'] or not attempt['source_unchanged_during_build']:
                raise ValueError('Build is not a recorded clean stable-source attempt')
            for row in attempt['source_inventory']:
                if digest(ROOT/row['path']) != row['sha256']:
                    raise ValueError('Rendered source changed; rebuild and re-inspect: '+row['path'])
        if audit['pdf_sha256'] != identity or visual[kind]['pdf_sha256'] != identity:
            raise ValueError('Audit or visual inspection describes another PDF')
        if (not audit['all_pages_rendered'] or not audit['all_fonts_embedded'] or
                audit['text_outside_page']):
            raise ValueError('A mechanical document check remains unresolved')
        artifacts.append(dict(binding(path), document=kind,
            page_count=audit['page_count'], two_clean_builds_identical=True,
            actual_build_pdf_sha256=[x['pdf_sha256'] for x in attempts],
            source_input_inventory=attempts[0]['source_inventory'],
            build_receipt=binding(VALIDATION/(kind+'_build_receipt.json')),
            page_and_font_audit=binding(VALIDATION/(kind+'_pdf_audit.json')),
            visual_review=binding(VALIDATION/'visual_review.json'),
            all_pages_rendered=True, all_fonts_embedded=True,
            text_outside_physical_page_count=0, invalid_internal_or_syntax_link_count=0,
            links_checked=verified_link_count(audit),
            external_link_contents_verified=False))
    evidence = [binding(p) for p in sorted(VALIDATION.iterdir()) if p.is_file()]
    catalog_paths = [
        'research/novelty/statement_catalog.v2.json',
        'research/novelty/theorem_crosswalk.v2.json',
        'research/novelty/literature_register.v2.json',
        'paper2/next-edition-candidate/indices/statement_index.json',
        'paper2/next-edition-candidate/indices/source_crosswalk.json',
        'docs/reference/next-edition-candidate/source_catalog.json',
        'research/post_v201/unified_integration/certification_target.v2.json',
        'research/post_v201/unified_integration/case_evidence_crosswalk.v2.json',
        'research/post_v201/unified_integration/review_decision_schema.v2.json']
    return {
        'format':'Permansson.PublicationCandidate.v2',
        'edition_date':'2026-12-09',
        'status':'COMPLETE_DOCUMENT_REVIEW_CANDIDATE_NOT_APPROVED_FOR_PUBLICATION',
        'source_identity_kind':'EXACT_FILE_BYTES_IN_CANDIDATE_WORKTREE',
        'new_git_commit_claimed':None,
        'artifacts':artifacts,
        'document_scope':{
            'manuscript_chapters':source['manuscript_chapters'],
            'retained_manuscript_chapters':31,
            'retained_technical_appendices':16,
            'retained_body_files_byte_identical':len(source['retained_manuscript_body']),
            'retained_numbered_items':source['historical_numbered_items'],
            'new_numbered_items':source['candidate_numbered_items'],
            'guide_retained_chapters':guide['retained_chapter_count'],
            'guide_new_chapters':guide['new_chapter_count'],
            'all_historical_guide_body_retained':True,
            'new_item_count_is_new_theorem_count':False},
        'retained_originals':catalog['historical_pins'],
        'source_catalogs':[binding(ROOT/p) for p in catalog_paths],
        'source_inventory':{
            'catalog':'paper2/next-edition-candidate/indices/source_crosswalk.json',
            'field':'source_module_inventory',
            'source_module_count':len(source['source_module_inventory']),
            'source_route_count':len(source['source_routes']),
            'route_semantic_equivalence_certified':False,
            'changed_source_requires_catalog_refresh':True},
        'literal_novelty_inventory':catalog['inventory_counts'],
        'novelty_comparison_status':{
            'targeted_rows':novelty['targeted_comparison_rows'],
            'open_rows':novelty['open_comparison_rows'],
            'priority_or_originality_accepted':False,
            'historical_reconciliation_rows':len(catalog['historical_reconciliations']),
            'historical_reconciliation_rows_open':sum(r['status']=='OPEN_SPECIFIC_HISTORICAL_RECONCILIATION' for r in catalog['historical_reconciliations']),
            'independent_reconciliation_complete':False},
        'historical_case_status':{
            'case_count':56,'required_distinct_declarations':259,
            'authenticated_complete_type_axiom_export_available':False,
            'independent_case_acceptance_changes':0,
            'detached_review_verifier_present':True,
            'independent_review_decisions_created':0},
        'executed_checks':{
            'focused_unittest_methods':29,'focused_test_result':'PASS',
            'focused_test_log':binding(VALIDATION/'focused-tests.log'),
            'neutral_numerical_replays':read(VALIDATION/'numerical_results.json'),
            'build_environment':binding(VALIDATION/'build_environment.json'),
            'mechanical_checks_infer_mathematical_correctness':False,
            'visual_review_kind':'ASSISTANT_LAYOUT_REVIEW_NOT_INDEPENDENT_ACCEPTANCE'},
        'evidence_files':evidence,
        'remaining_obligations':[
            'Execute and authenticate the complete 259-declaration type/axiom export at the exact source identity; parser acceptance alone does not do so.',
            'Obtain scoped independent decisions for the 56 historical cases; no original acceptance state was promoted.',
            'Resolve the open historical manuscript/formal-core reconciliation rows against full literal statements and assumptions.',
            'Complete statement-specific primary-text comparisons for rows still marked open; neither source compilation nor absence of a search hit establishes novelty.',
            'Complete independent mathematical and source-to-prose semantic review; layout inspection and name concordance do not certify every equation or equivalence.',
            'Establish applicable provider, kernel enforcement, installed-artifact and platform qualification through their separate actual execution records.',
            'Obtain an explicit publication decision for this exact edition and its final source identity.'],
        'publication_approved':False,
        'independent_review_completed':False,
        'independent_review':None,
        'empirical_identification_established':False,
        'kernel_qualification_inferred':False,
        'active_application_qualification_inferred':False,
        'mathematical_correctness_certified':False}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    generated=make_manifest()
    if args.write:
        TARGET.write_text(json.dumps(generated,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    elif read(TARGET)!=generated:
        raise ValueError('Publication candidate manifest is stale; refresh after source catalogs')
    print(json.dumps({'status':'PUBLICATION_CANDIDATE_BINDINGS_PASS',
                      'artifacts':[(r['document'],r['page_count']) for r in generated['artifacts']],
                      'publication_approved':False}))


if __name__=='__main__':
    main()
