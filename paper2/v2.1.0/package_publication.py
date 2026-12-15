#!/usr/bin/env python3
"""Build or check the deterministic v2.1.0 document source companion.

The companion contains document sources, tools, catalogs and actual validation
records. The PDFs are separate release assets. All paths are relative to the
repository root. No publication or independent-review decision is made here.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile
import update_manifest

ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT/'paper2/v2.1.0'
GUIDE = ROOT/'docs/reference/v2.1.0'
ARCHIVE = PAPER/'Permansson_Publication_v2.1.0_Source_Companion.zip'
SUMS = PAPER/'SHA256SUMS'
CONTENTS = 'PUBLICATION_SOURCE_CONTENTS.json'
DATE = (2026,12,15,12,0,0)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def source_files():
    selected=[]
    for directory in [PAPER, GUIDE]:
        for path in directory.rglob('*'):
            if (not path.is_file() or path.suffix in {'.pdf','.zip','.pyc'}
                    or '__pycache__' in path.parts or path == SUMS):
                continue
            selected.append(path)
    return sorted(selected)


def expected_archive():
    files = source_files()
    payload = {p.relative_to(ROOT).as_posix():p.read_bytes() for p in files}
    inventory = {'format':'Permansson.PublicationSourceContents.v2.1.0',
        'edition':'2.1.0',
        'member_inventory_excludes_itself':True,
        'members':[{'path':name,'sha256':digest(raw),'bytes':len(raw)}
                   for name,raw in sorted(payload.items())],
        'pdfs_distributed_separately':True,
        'full_formal_repository_included':False}
    payload[CONTENTS] = (json.dumps(inventory,indent=2,ensure_ascii=False)+'\n').encode()
    stream=io.BytesIO()
    with zipfile.ZipFile(stream,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,raw in sorted(payload.items()):
            info=zipfile.ZipInfo(name,date_time=DATE)
            info.compress_type=zipfile.ZIP_DEFLATED
            info.create_system=3
            info.external_attr=(0o100644 << 16)
            z.writestr(info,raw,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    return stream.getvalue(),payload


def checksums(archive_bytes):
    assets = [PAPER/'Permansson_Regimes_v2.1.0.pdf',
              GUIDE/'Permansson_Reference_v2.1.0.pdf',
              PAPER/'publication_manifest.json',ARCHIVE]
    return ''.join(digest(archive_bytes if p == ARCHIVE else p.read_bytes())+'  '
                   +p.relative_to(ROOT).as_posix()+'\n' for p in assets)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--check',action='store_true')
    args=parser.parse_args()
    actual = update_manifest.make_manifest()
    if update_manifest.read(PAPER/'publication_manifest.json') != actual:
        raise ValueError('Publication bindings are stale; validate and refresh them first')
    archive,payload=expected_archive()
    sums=checksums(archive)
    if args.write:
        ARCHIVE.write_bytes(archive)
        SUMS.write_text(sums)
    else:
        if ARCHIVE.read_bytes()!=archive:
            raise ValueError('Source companion does not contain the exact current edition inputs')
        if SUMS.read_text()!=sums:
            raise ValueError('Publication checksum set is stale')
    with zipfile.ZipFile(ARCHIVE) as z:
        if set(z.namelist()) != set(payload) or len(z.namelist()) != len(payload):
            raise ValueError('Missing, duplicate or unregistered source companion member')
        for name,raw in payload.items():
            if z.read(name)!=raw:
                raise ValueError('Source companion member bytes differ: '+name)
    print(json.dumps({'status':'PUBLICATION_PACKAGE_PASS','edition':'2.1.0',
        'source_companion_sha256':digest(archive),'source_companion_bytes':len(archive),
        'source_companion_members':len(payload),'release_assets_checked':4,
        'publication_delivery_inferred':False}))

if __name__ == '__main__':
    main()
