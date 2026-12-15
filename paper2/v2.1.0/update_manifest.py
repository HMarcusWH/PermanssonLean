#!/usr/bin/env python3
"""Validate and bind the actual v2.1.0 document and reproduction evidence.

Read-only by default. --write explicitly refreshes publication_manifest.json.
This does not authorize or perform a GitHub release, compile Lean, qualify an
application artifact, or produce an independent scholarly review decision.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import build_index

ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT / 'paper2/v2.1.0'
GUIDE = ROOT / 'docs/reference/v2.1.0'
VALIDATION = PAPER / 'validation'
TARGET = PAPER / 'publication_manifest.json'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def binding(path):
    return {'path':path.relative_to(ROOT).as_posix(),
            'sha256':digest(path), 'bytes':path.stat().st_size}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def make_manifest():
    literal = build_index.validate_generated(ROOT)
    source = read(PAPER/'indices/source_crosswalk.json')
    guide = read(GUIDE/'source_catalog.json')
    visual = read(VALIDATION/'visual_review.json')
    require(visual.get('review_kind') == 'ASSISTANT_LAYOUT_REVIEW', 'Wrong visual review kind')
    require(visual.get('independent_scholarly_review') is False,
            'Layout inspection must not manufacture independent acceptance')
    artifacts = []
    for kind, path in [
        ('manuscript', PAPER/'Permansson_Regimes_v2.1.0.pdf'),
        ('guide', GUIDE/'Permansson_Reference_v2.1.0.pdf')]:
        receipt_path = VALIDATION/(kind+'_build_receipt.json')
        audit_path = VALIDATION/(kind+'_pdf_audit.json')
        receipt, audit, identity = read(receipt_path), read(audit_path), digest(path)
        attempts = receipt['results']
        require(len(attempts) == 2 and {a['attempt'] for a in attempts} == {1,2},
                f'{kind}: exactly two real build attempts required')
        require(len({a['commands'][0]['cwd']+'|'+str(Path(a['pdf']).parent) for a in attempts}) == 2,
                f'{kind}: build output directories must be distinct')
        require(receipt['build_script_sha256'] == digest(PAPER/'build_publication.py'),
                'Build script changed after execution')
        require(receipt['source_date_epoch'] == '1797336000', 'Wrong edition build clock')
        require(receipt['comparisons'][kind]['pdf_bytes_identical'] is True,
                f'{kind}: reproduction did not establish byte identity')
        for attempt in attempts:
            require(attempt['document'] == kind and attempt['pdf_sha256'] == identity
                    and attempt['bytes'] == path.stat().st_size,
                    f'{kind}: build receipt does not describe the delivered bytes')
            require(attempt['clean_directory'] and attempt['source_unchanged_during_build'],
                    f'{kind}: source stability or clean build is missing')
            require(not attempt['layout_warning_lines'], f'{kind}: unresolved layout warnings')
            for row in attempt['source_inventory']:
                require(digest(ROOT/row['path']) == row['sha256'],
                        'Rendered input changed; rebuild and re-inspect: '+row['path'])
            for command in attempt['commands']:
                require(command['exit_code'] == 0, f'{kind}: unsuccessful build command')
                log_name = Path(command['log']).name
                log = VALIDATION/f"{kind}_{attempt['attempt']}_{log_name}.gz"
                require(hashlib.sha256(gzip.decompress(log.read_bytes())).hexdigest()
                        == command['log_sha256'], f'{kind}: build log binding is stale')
            texlog = VALIDATION/f"{kind}_{attempt['attempt']}_tex.log.gz"
            require(hashlib.sha256(gzip.decompress(texlog.read_bytes())).hexdigest()
                    == attempt['tex_log_sha256'], f'{kind}: TeX log binding is stale')
        require(attempts[0]['source_inventory'] == attempts[1]['source_inventory'],
                f'{kind}: the two builds used different input inventories')
        require(audit['pdf_sha256'] == identity and visual[kind]['pdf_sha256'] == identity,
                f'{kind}: audit or inspection describes another PDF')
        require(audit['all_pages_rendered'] and len(audit['pages']) == audit['page_count'],
                f'{kind}: not every page was rendered')
        require(audit['all_fonts_embedded'] and all(f['embedded'] for f in audit['fonts'])
                and not audit['text_outside_page'], f'{kind}: font or overflow failure')
        require(audit['links_checked'] == len(audit['links']) and audit['invalid_link_count'] == 0
                and all(link['valid'] is True for link in audit['links']),
                f'{kind}: missing or invalid link evidence')
        inspected = visual[kind]
        require(inspected['layout_accepted'] is True and inspected['contact_sheets'],
                f'{kind}: actual layout inspection is missing')
        contacts = {Path(c['path']).name:c for c in audit['contact_sheets']}
        require({r['file'] for r in inspected['contact_sheets']} == set(contacts),
                f'{kind}: the visual record must identify every contact sheet inspected')
        for row in inspected['contact_sheets']:
            require(row['sha256'] == contacts[row['file']]['sha256'],
                    f'{kind}: a contact sheet identity changed')
        for row in inspected['full_size_pages']:
            require(type(row['page']) is int and 1 <= row['page'] <= audit['page_count'],
                    f'{kind}: invalid inspected page number')
            require(row['png_sha256'] == audit['pages'][row['page']-1]['png_sha256'],
                    f'{kind}: inspected page identity changed')
        artifacts.append(dict(binding(path), document=kind,
            page_count=audit['page_count'], two_clean_builds_identical=True,
            actual_build_pdf_sha256=[x['pdf_sha256'] for x in attempts],
            source_input_inventory=attempts[0]['source_inventory'],
            build_receipt=binding(receipt_path), page_and_font_audit=binding(audit_path),
            visual_review=binding(VALIDATION/'visual_review.json'),
            all_pages_rendered=True, all_fonts_embedded=True,
            text_outside_physical_page_count=0, invalid_internal_or_syntax_link_count=0,
            links_checked=audit['links_checked'], external_link_contents_verified=False))
    numbers = read(VALIDATION/'numerical_results.json')
    require(numbers['status'] == 'PASS' and len(numbers['scripts']) == 4,
            'Four actual neutral numerical replays are required')
    for row in numbers['scripts']:
        require(row['exit_code'] == 0 and digest(ROOT/row['path']) == row['sha256'],
                'Numerical script changed or failed')
        require(digest(VALIDATION/(Path(row['path']).name+'.stdout')) == row['stdout_sha256'],
                'Numerical output binding changed')
    editorial = read(VALIDATION/'editorial_inventory.json')
    for row in editorial['changed_tex_files']:
        require(digest(ROOT/row['path']) == row['sha256']
                and digest(ROOT/row['prior_path']) == row['prior_sha256'],
                'Editorial change inventory is stale')
    for row in editorial['directly_inspected_lean_files']:
        require(digest(ROOT/row['path']) == row['sha256'], 'Reviewed Lean source changed')
    novelty = read(ROOT/'research/novelty/theorem_crosswalk.v2.json')
    counts = source['numbered_item_kinds']
    tools = ['build_index.py','build_publication.py','bootstrap_tex_support.py',
             'audit_pdf.py','update_manifest.py','package_publication.py']
    return {
        'format':'Permansson.PublicationManifest.v2.1.0',
        'version':'2.1.0', 'edition_date':'2026-12-15',
        'edition_kind':'AUTHOR_PREPRINT',
        'status':'DOCUMENTS_AND_REPRODUCTION_PREPARED',
        'publication_delivery_record':'SEPARATE_GIT_AND_RELEASE_METADATA',
        'mathematical_implementation_baseline':'80a093c892fbaca2f6f4e3fbd479c52ea95af561',
        'final_release_commit_claimed':None,
        'source_identity_kind':'EXACT_EDITION_FILE_BYTES',
        'artifacts':artifacts,
        'document_scope':{
            'manuscript_chapters':source['manuscript_chapters'],
            'retained_manuscript_chapters':31,
            'retained_technical_appendices':16,
            'retained_body_files_byte_identical':len(source['retained_manuscript_body']),
            'retained_numbered_items':source['historical_numbered_items'],
            'integration_numbered_items':source['candidate_numbered_items'],
            'numbered_items':literal['statement_count'],
            'numbered_item_kinds':counts,
            'guide_retained_chapters':guide['retained_chapter_count'],
            'guide_new_chapters':guide['new_chapter_count'],
            'all_historical_guide_body_retained':True,
            'new_item_count_is_new_theorem_count':False,
            'numbered_item_wording_changes_from_december_candidate':[
                {'label':r['label'],'before_sha256':r['before_sha256'],'after_sha256':r['after_sha256']}
                for r in editorial['changed_numbered_items']]},
        'retained_originals':source['historical_preservation'],
        'source_catalogs':[binding(p) for p in [PAPER/'indices/statement_index.json',
            PAPER/'indices/source_crosswalk.json', GUIDE/'source_catalog.json']],
        'source_inventory':{
            'source_module_count':len(source['source_module_inventory']),
            'printed_source_route_count':len(source['source_routes']),
            'route_semantic_equivalence_certified':False},
        'associated_application':{
            'version':'0.3.0', 'unified_profile_count':20, 'profile_mode_pairs':30,
            'literal_example_count':47, 'retained_numeric_profiles':26,
            'counts_are_disjoint':False, 'platform':'Linux x86_64',
            'python_minors':['3.12','3.13'],
            'application_execution_or_installation_inferred_from_publication':False},
        'retained_review_boundaries':{
            'historical_cases':{'PENDING':15,'PARTIAL_SCOPE':30,'SOURCE_PRESENT_REVIEW_PENDING':11},
            'historical_case_acceptance_changes':0,
            'novelty_targeted_rows':novelty['targeted_comparison_rows'],
            'novelty_open_rows':novelty['open_comparison_rows'],
            'priority_or_originality_accepted':False,
            'independent_scholarly_review_completed':False,
            'new_kernel_execution_claimed':False,
            'empirical_identification_established':False,
            'external_provider_admission_inferred':False},
        'executed_checks':{
            'literal_concordance':literal,
            'neutral_numerical_replays':binding(VALIDATION/'numerical_results.json'),
            'build_environment':binding(VALIDATION/'build_environment.json'),
            'editorial_inventory':binding(VALIDATION/'editorial_inventory.json'),
            'visual_review_kind':'ASSISTANT_LAYOUT_REVIEW',
            'mechanical_checks_infer_mathematical_correctness':False},
        'maintenance_tools':[binding(PAPER/name) for name in tools],
        'evidence_files':[binding(p) for p in sorted(VALIDATION.iterdir()) if p.is_file()],
        'remaining_separate_work':[
            'Independent statement-level source/prose review and historical case acceptance.',
            'Open statement-specific primary-text and historical reconciliation comparisons.',
            'Admission of experimental aggregate external-provider and full interoperability scope.',
            'Application installed-artifact and delivery records for their own exact source and assets.'
        ]}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    generated=make_manifest()
    if args.write:
        TARGET.write_text(json.dumps(generated,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    else:
        require(read(TARGET) == generated, 'Publication manifest is stale; refresh actual evidence before writing')
    print(json.dumps({'status':'PUBLICATION_BINDINGS_PASS','edition':'2.1.0',
        'artifacts':[(r['document'],r['page_count']) for r in generated['artifacts']],
        'independent_review_completed':False,'publication_delivery_inferred':False}))

if __name__ == '__main__':
    main()
