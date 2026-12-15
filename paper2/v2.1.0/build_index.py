#!/usr/bin/env python3
"""Literal v2.1.0 source, statement, guide and historical preservation checks.

This does not certify prose/theorem equivalence or kernel execution. The source
snapshot is generated after implementation and must be refreshed if bytes move.
"""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verification.research import novelty_catalog_v2 as novelty

ROOT = Path(__file__).resolve().parents[2]
PAPER = Path('paper2/v2.1.0')
GUIDE = Path('docs/reference/v2.1.0')
KINDS = 'theorem|proposition|lemma|corollary|claim|definition|assumption|construction|algorithm|example|counterexample|problem|openproblem'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def inventory(root=ROOT):
    root = Path(root)
    candidate = root / PAPER
    old = novelty.archived_sources(root)
    preserved_names = [f'sections/C{i:02}.tex' for i in range(1,32)] + sorted(
        name for name in old if re.fullmatch(r'appendices/[A-P]_.+\.tex',name))
    preserved = []
    for name in preserved_names:
        raw = (candidate / name).read_bytes()
        if raw != old[name]:
            raise ValueError('historical chapter or appendix changed: ' + name)
        preserved.append({'candidate_path': str(PAPER / name), 'historical_archive_member': novelty.PREFIX + name,
                          'sha256': digest(raw)})
    if len(preserved) != 47:
        raise ValueError('complete historical manuscript body required')
    files = [candidate/'main.tex', candidate/'abstract.tex'] + [candidate/f'sections/C{i:02}.tex' for i in range(1,38)] + [candidate/name for name in preserved_names[31:]] + [candidate/'appendices/compatibility.tex']
    labels, refs, statements, sources, missing = collections.defaultdict(list), [], [], [], []
    citations = []
    for path in files:
        text = path.read_text()
        relative = path.relative_to(root).as_posix()
        for m in re.finditer(r'\\label\{([^}]+)\}', text):
            labels[m[1]].append(relative)
        refs += [(m[1],relative) for m in re.finditer(r'\\(?:ref|eqref|pageref)\{([^}]+)\}',text)]
        for m in re.finditer(r'\\(?:input|missinginput)\{([^}]+)\}',text):
            target = candidate / m[1]
            if not target.suffix: target=target.with_suffix('.tex')
            if not target.is_file(): missing.append(str(target))
        for m in re.finditer(r'\\cite(?:p|t|alp|author|year)?(?:\[[^\]]*\])*\{([^}]+)\}',text):
            citations += [(k.strip(),relative) for k in m[1].split(',')]
        for m in re.finditer(r'\\begin\{('+KINDS+r')\}(?:\[([^\]]*)\])?',text):
            ending='\\end{'+m[1]+'}'
            end=text.find(ending,m.end())
            if end<0: raise ValueError('unterminated mathematical item: '+relative)
            literal=text[m.start():end+len(ending)]
            label=re.search(r'\\label\{([^}]+)\}',literal)
            if not label: raise ValueError('unlabelled mathematical item: '+relative)
            statements.append({'label':label[1],'kind':m[1],'title':m[2] or m[1].capitalize(),
                               'file':path.relative_to(candidate).as_posix(),
                               'line':text.count('\n',0,m.start())+1,
                               'literal_statement_tex':literal,
                               'statement_sha256':digest(literal.encode()),
                               'status':'AUTHOR_PREPRINT_SEMANTIC_REVIEW_SEPARATE'})
        for m in re.finditer(r'\\(src|candsrc)\{([^}]+)\}\{([^}]+)\}',text):
            source=root/m[2]
            if not source.is_file(): raise ValueError('missing source: '+m[2])
            data=source.read_bytes()
            literal_found=m[3] in data.decode('utf-8-sig',errors='replace')
            if m[1]=='candsrc' and not literal_found:
                raise ValueError('missing candidate source declaration: '+m[3])
            previous=list(re.finditer(r'\\label\{([^}]+)\}',text[:m.start()]))
            sources.append({'source_path':m[2],'source_name':m[3], 'source_sha256':digest(data),
                            'manuscript_file':path.relative_to(candidate).as_posix(),
                            'manuscript_line':text.count('\n',0,m.start())+1,
                            'nearest_preceding_label':previous[-1][1] if previous else None,
                            'source_role':'INTEGRATION_SOURCE' if m[1]=='candsrc' else 'RETAINED_HISTORICAL_ROUTE',
                            'literal_source_name_found':literal_found,
                            'full_type_execution':'SEPARATE_KERNEL_RECEIPT_REQUIRED',
                            'semantic_equivalence_certified':False})
    duplicate={k:v for k,v in labels.items() if len(v)>1}
    unresolved=[(k,p) for k,p in refs if k not in labels]
    bib=set(re.findall(r'@\w+\{([^,]+),',(candidate/'references.bib').read_text()))
    bad_cites=[(k,p) for k,p in citations if k not in bib]
    if duplicate or unresolved or missing or bad_cites:
        raise ValueError(json.dumps({'duplicate_labels':duplicate,'unresolved_references':unresolved,
                                     'missing_inputs':missing,'missing_bibliography_keys':bad_cites}))
    old_labels={x['label'] for x in json.loads((root/novelty.PAPER/'indices/statement_index.json').read_text())}
    old_rows=[x for x in statements if x['label'] in old_labels]
    if len(old_rows)!=147:
        raise ValueError('historical147 statement coverage changed')
    by_label={x['label']:x for x in statements}
    for x in novelty.paper_rows(root):
        if by_label[x['literal_label']]['literal_statement_tex']!=x['literal_statement_tex']:
            raise ValueError('historical literal statement changed: '+x['literal_label'])
    guide=(root/GUIDE/'README.md').read_text()
    old_guide=(root/novelty.GUIDE).read_text().split('---',2)[2].lstrip()
    if old_guide not in guide:
        raise ValueError('complete retained guide body missing or changed')
    new_guide=(root/GUIDE/'unified_volume.md').read_text()
    if not guide.endswith(new_guide): raise ValueError('guide integrated volume mismatch')
    chapters=re.findall(r'^## (G\d\d)\. (.+)$',new_guide,re.M)
    if [x[0] for x in chapters]!=[f'G{i:02}' for i in range(1,9)]:
        raise ValueError('complete new guide chapters required')
    for cid,title in chapters:
        chunk=new_guide.split('## '+cid+'. ',1)[1].split('\n## ',1)[0]
        if not all(token in chunk for token in ['**Objective.**','**Definition.**','**Source correspondence.**','**Claim boundary.**']):
            raise ValueError('incomplete guide chapter: '+cid)
    module_paths=sorted([root/'PermanssonLean.lean',root/'PermanssonResearch.lean']+list((root/'PermanssonLean').rglob('*.lean'))+list((root/'PermanssonResearch').rglob('*.lean')))
    modules=[{'path':p.relative_to(root).as_posix(),'sha256':digest(p.read_bytes()),
              'status':'SOURCE_PRESENT_EXECUTION_AND_SEMANTIC_REVIEW_SEPARATE'} for p in module_paths]
    cases=json.loads((root/novelty.CASE_DOSSIER).read_text())
    if len(cases['cases'])!=56 or cases['accepted_case_count']!=0:
        raise ValueError('historical case acceptance changed')
    counts=dict(collections.Counter(x['kind'] for x in statements))
    crosswalk={'format':'Permansson.Publication.SourceCrosswalk.v2.1.0',
               'status':'LITERAL_CONCORDANCE_NOT_SEMANTIC_OR_KERNEL_CERTIFICATION',
               'historical_preservation':novelty.historical_pins(root),
               'retained_manuscript_body':preserved,
               'manuscript_chapters':37,'historical_numbered_items':147,
               'candidate_numbered_items':len(statements)-147,'numbered_item_kinds':counts,
               'source_routes':sources,
               'case_keys':[c['case_key'] for c in cases['cases']],
               'manuscript_source_files':[{'path':p.relative_to(root).as_posix(),'sha256':digest(p.read_bytes())} for p in files],
               'manuscript_build_support_files':[{'path':str(PAPER/name),'sha256':digest((candidate/name).read_bytes())}
                   for name in ['preamble.tex','references.bib','appendices/generated_statement_index.tex']],
               'source_module_inventory':modules,
               'guide_chapters':[{'id':k,'title':v} for k,v in chapters],
               'edition_kind':'AUTHOR_PREPRINT','independent_review':None,
               'active_application_support_inferred':False}
    source_catalog={'format':'Permansson.Reference.SourceCatalog.v2.1.0',
                    'guide_path':str(GUIDE/'README.md'),'guide_sha256':digest(guide.encode()),
                    'historical_guide_sha256':digest((root/novelty.GUIDE).read_bytes()),
                    'retained_chapter_count':46,'new_chapter_count':8,
                    'guide_build_support_files':[{'path':str(GUIDE/name),'sha256':digest((root/GUIDE/name).read_bytes())}
                        for name in ['pdf_header.tex','breakable_code.lua']],
                    'source_modules':modules,'manuscript_crosswalk_sha256':digest(novelty.canonical(crosswalk)),
                    'case_keys':crosswalk['case_keys'],'edition_kind':'AUTHOR_PREPRINT',
                    'kernel_execution_inferred':False,'independent_review':None}
    return statements,crosswalk,source_catalog


def write_inventory(root=ROOT):
    root=Path(root)
    statements,crosswalk,guide=inventory(root)
    lines=[r'\begin{longtable}{L{.25\linewidth}L{.62\linewidth}}',
           r'\toprule Item & Statement or construction\\\midrule\endfirsthead',
           r'\toprule Item & Statement or construction\\\midrule\endhead',r'\bottomrule\endfoot']
    for row in statements:
        lines.append(row['kind'].capitalize()+r'~\ref{'+row['label']+'} & '+row['title']+r'\\')
    lines.append(r'\end{longtable}')
    (root/PAPER/'appendices/generated_statement_index.tex').write_text('\n'.join(lines)+'\n')
    # Bind the actual regenerated printed index and every build-support source.
    statements,crosswalk,guide=inventory(root)
    write_json(root/PAPER/'indices/statement_index.json',statements)
    write_json(root/PAPER/'indices/source_crosswalk.json',crosswalk)
    write_json(root/GUIDE/'source_catalog.json',guide)
    return crosswalk


def validate_generated(root=ROOT):
    root=Path(root);statements,crosswalk,guide=inventory(root)
    for p,want in [(PAPER/'indices/statement_index.json',statements),(PAPER/'indices/source_crosswalk.json',crosswalk),(GUIDE/'source_catalog.json',guide)]:
        if json.loads((root/p).read_text())!=want: raise ValueError('stale or promoted generated catalog: '+str(p))
    return {'status':'LITERAL_CONCORDANCE_PASS_NOT_SEMANTIC_CERTIFICATION','statement_count':len(statements),
            'manuscript_chapters':37,'guide_chapters':54,'cases':56}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--write',action='store_true');args=p.parse_args()
    if args.write: write_inventory()
    print(json.dumps(validate_generated(),sort_keys=True))
