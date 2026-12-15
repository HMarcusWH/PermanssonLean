#!/usr/bin/env python3
"""Build both complete v2.1.0 author-preprint documents twice in clean temporary directories.

This is document reproduction, not mathematical or publication acceptance.
The host needs pandoc, latexmk and a working pdfLaTeX/XeLaTeX installation.
Use --tex-support-dir only for a locally bootstrapped format/map directory.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT / 'paper2/v2.1.0'
GUIDE = ROOT / 'docs/reference/v2.1.0'
EPOCH = '1797336000'  # 2026-12-15 12:00:00 UTC, publication edition date.


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_inventory(kind):
    paths = (sorted(PAPER.rglob('*.tex')) + sorted(PAPER.rglob('*.bib'))
             if kind == 'manuscript' else [GUIDE/'README.md', GUIDE/'pdf_header.tex', GUIDE/'breakable_code.lua'])
    return [{'path':p.relative_to(ROOT).as_posix(),'sha256':sha(p)} for p in paths]


def execute(command, cwd, env, log):
    with log.open('wb') as stream:
        run = subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                             stderr=subprocess.STDOUT, timeout=600)
    if run.returncode:
        raise RuntimeError(f'Command failed ({run.returncode}); see {log}')
    return {'command': command, 'cwd': str(cwd), 'exit_code': run.returncode,
            'log': str(log), 'log_sha256': sha(log)}


def build_one(kind, attempt, output, env):
    before = source_inventory(kind)
    work = output / f'{kind}-{attempt}'
    work.mkdir()  # A nonempty or reused directory is never a clean attempt.
    commands = []
    if kind == 'manuscript':
        command = ['latexmk', '-pdf', '-interaction=nonstopmode', '-halt-on-error',
                   '-outdir=' + str(work), 'main.tex']
        commands.append(execute(command, PAPER, env, work/'build.log'))
        pdf = work/'main.pdf'
        texlog = work/'main.log'
    else:
        command = ['pandoc', 'README.md', '--from=markdown', '--standalone',
                   '--table-of-contents', '--toc-depth=2', '-V', 'documentclass=report',
                   '-V', 'fontsize=10pt', '-V', 'papersize=a4', '-V', 'geometry:margin=23mm',
                   '-V', 'mainfont=DejaVu Serif', '-V', 'monofont=DejaVu Sans Mono',
                   '-V', 'monofontoptions=Scale=0.82', '-V', 'colorlinks=true',
                   '-V', 'urlcolor=blue', '--include-in-header=pdf_header.tex',
                   '--lua-filter=breakable_code.lua',
                   '-o', str(work/'guide.tex')]
        commands.append(execute(command, GUIDE, env, work/'pandoc.log'))
        command = ['latexmk', '-xelatex', '-interaction=nonstopmode', '-halt-on-error',
                   '-outdir=' + str(work), 'guide.tex']
        commands.append(execute(command, work, env, work/'build.log'))
        pdf = work/'guide.pdf'
        texlog = work/'guide.log'
    warnings = [line for line in texlog.read_text(errors='replace').splitlines()
                if any(w in line for w in ['Overfull', 'Missing character:',
                                           'undefined references', 'undefined citations'])]
    if source_inventory(kind) != before:
        raise RuntimeError('Document source changed during clean build: ' + kind)
    return {'document': kind, 'attempt': attempt, 'clean_directory': True,
            'pdf': str(pdf), 'pdf_sha256': sha(pdf), 'bytes': pdf.stat().st_size,
            'commands': commands, 'layout_warning_lines': warnings,
            'tex_log_sha256': sha(texlog), 'source_inventory':before,
            'source_unchanged_during_build':True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--tex-support-dir', type=Path)
    parser.add_argument('--documents', nargs='+', choices=['manuscript','guide'],
                        default=['manuscript','guide'])
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE='1')
    if args.tex_support_dir:
        support = str(args.tex_support_dir.resolve())
        env.update(TEXMF='{/usr/share/texlive/texmf-dist,/usr/share/texmf}',
                   TEXFORMATS=support, TEXFONTMAPS=support + ':')
    selected_kinds = list(dict.fromkeys(args.documents))
    jobs = [(kind, attempt) for kind in selected_kinds for attempt in [1,2]]
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(lambda job: build_one(*job, output, env), jobs))
    comparisons = {}
    for kind in selected_kinds:
        selected = [r for r in results if r['document'] == kind]
        comparisons[kind] = {'pdf_bytes_identical': selected[0]['pdf_sha256'] == selected[1]['pdf_sha256'],
                             'sha256': [r['pdf_sha256'] for r in selected]}
    report = {'format': 'Permansson.PublicationBuildReceipt.v2.1.0',
              'source_date_epoch': EPOCH, 'results': results, 'comparisons': comparisons,
              'build_script_sha256':sha(Path(__file__)),
              'visual_review_performed': False, 'mathematical_acceptance_inferred': False,
              'independent_review': None, 'edition_kind': 'AUTHOR_PREPRINT', 'release_delivery_inferred': False}
    (output/'build_receipt.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(comparisons, indent=2))
    if not all(row['pdf_bytes_identical'] for row in comparisons.values()):
        raise RuntimeError('Clean builds differ; inspect the retained evidence before delivery')


if __name__ == '__main__':
    main()
