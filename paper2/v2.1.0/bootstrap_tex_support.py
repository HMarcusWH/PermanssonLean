#!/usr/bin/env python3
"""Create local TeX format/map indexes when a minimal TeX installation lacks them.

Ordinary complete TeX installations do not need this helper. It uses only the
installed TeX sources and fonts, writes only the requested fresh output folder,
and records the actual commands and file hashes for the publication build.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

EPOCH = '1797336000'
TEXMF = '{/usr/share/texlive/texmf-dist,/usr/share/texmf}'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, TEXMF=TEXMF, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE='1')
    commands = [
        ['pdftex', '-ini', '-etex', '-interaction=nonstopmode', '-halt-on-error',
         '-jobname=pdflatex', r'\input pdftexconfig.tex \input latex.ltx'],
        ['xetex', '-ini', '-etex', '-interaction=nonstopmode', '-halt-on-error',
         '-jobname=xelatex', r'\input latex.ltx'],
    ]
    executions = []
    for i, command in enumerate(commands, 1):
        log = output / f'format-{i}.log'
        with log.open('wb') as stream:
            run = subprocess.run(command, cwd=output, env=env, stdout=stream,
                                 stderr=subprocess.STDOUT, timeout=180)
        executions.append({'command':command, 'returncode':run.returncode,
                           'log':log.name, 'log_sha256':sha(log)})
        if run.returncode:
            raise RuntimeError(f'TeX format generation failed; inspect {log}')
    maps = (sorted(Path('/usr/share/texmf/fonts/map/dvips/lm').glob('*.map'))
            + sorted(Path('/usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts').glob('*.map'))
            + [Path('/usr/share/texlive/texmf-dist/fonts/map/dvips/tetex/pdftex35.map')])
    entries = {}
    for path in maps:
        for line in path.read_text().splitlines():
            line = line.strip()
            if line and not line.startswith(('%', '#')):
                entries.setdefault(line.split()[0], line)
    if len(entries) < 100:
        raise ValueError('Installed TeX font maps are incomplete')
    (output/'pdftex.map').write_text('\n'.join(entries.values())+'\n')
    report = {'format':'Permansson.LocalTeXSupport.v2.1.0', 'source_date_epoch':EPOCH,
              'texmf':TEXMF, 'commands':executions,
              'map_inputs':[{'path':str(p),'sha256':sha(p)} for p in maps],
              'files':[{'name':name,'sha256':sha(output/name),'bytes':(output/name).stat().st_size}
                       for name in ['pdflatex.fmt','xelatex.fmt','pdftex.map']]}
    (output/'support_receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':'LOCAL_TEX_SUPPORT_CREATED','map_entries':len(entries),
                      'output':str(output)},sort_keys=True))

if __name__ == '__main__':
    main()
