#!/usr/bin/env python3
"""Render every page and record mechanical PDF checks without claiming review.

Requires PyMuPDF and Pillow in the document build environment.  Contact sheets
help a reader inspect layout; this script never claims an equation is correct.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
from urllib.parse import urlparse
import fitz
from PIL import Image, ImageDraw, ImageOps


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def audit(pdf_path, output):
    output.mkdir(parents=True, exist_ok=True)
    doc = fitz.open(pdf_path)
    pages, fonts, links, overflow, contact = [], {}, [], [], []
    for i, page in enumerate(doc):
        text = page.get_text()
        spans = [s for block in page.get_text('dict')['blocks'] if 'lines' in block
                 for line in block['lines'] for s in line['spans']]
        for span in spans:
            box = fitz.Rect(span['bbox'])
            if box.x0 < -0.5 or box.y0 < -0.5 or box.x1 > page.rect.width+0.5 or box.y1 > page.rect.height+0.5:
                overflow.append({'page': i+1, 'bbox': list(box), 'text': span['text']})
        for font in page.get_fonts(full=True):
            if font[0] in fonts: continue
            name, ext, kind, data = doc.extract_font(font[0])
            fonts[font[0]] = {'name': name, 'extension': ext, 'kind': kind,
                              'embedded': bool(data), 'sha256': sha(data) if data else None}
        for link in page.get_links():
            kind = link['kind']
            row = {'page': i+1, 'kind': kind}
            if kind in {fitz.LINK_GOTO, fitz.LINK_NAMED}:
                row.update(destination_page=link.get('page',-1)+1,
                           valid=0 <= link.get('page',-1) < len(doc))
                if 'nameddest' in link:
                    row['named_destination'] = link['nameddest']
            elif kind == fitz.LINK_URI:
                uri = link.get('uri',''); parsed = urlparse(uri)
                row.update(uri=uri, valid=parsed.scheme in {'https','http','mailto'},
                           remote_content_fetched=False)
            else:
                row.update(valid=False, details=str(link))
            links.append(row)
        pix = page.get_pixmap(matrix=fitz.Matrix(100/72,100/72), alpha=False)
        raw = pix.tobytes('png'); path = output/f'page-{i+1:03}.png'; path.write_bytes(raw)
        pages.append({'page':i+1, 'dimensions_points':list(page.rect),
                      'raster_dimensions':[pix.width,pix.height],
                      'raster_sha256':sha(pix.samples), 'png_sha256':sha(raw),
                      'text_sha256':sha(text.encode()), 'text_characters':len(text)})
    for start in range(0,len(doc),16):
        canvas = Image.new('RGB',(1280,1840),'#e6e8eb')
        draw = ImageDraw.Draw(canvas)
        for index in range(start,min(start+16,len(doc))):
            col=(index-start)%4; row=(index-start)//4
            image=Image.open(output/f'page-{index+1:03}.png').convert('RGB')
            image=ImageOps.contain(image,(300,424))
            x=col*320+(320-image.width)//2; y=row*460+24
            canvas.paste(image,(x,y));draw.text((col*320+12,row*460+5),f'Page {index+1}',fill='black')
        path=output/f'contact-{start//16+1:02}.png';canvas.save(path)
        contact.append({'path':str(path),'pages':list(range(start+1,min(start+17,len(doc)+1))),
                        'sha256':sha(path.read_bytes())})
    result={'format':'Permansson.PDFMechanicalAudit.v2','pdf':str(pdf_path),
            'pdf_sha256':sha(pdf_path.read_bytes()),'page_count':len(doc),'raster_dpi':100,
            'all_pages_rendered':True,'pages':pages,'fonts':list(fonts.values()),
            'all_fonts_embedded':all(f['embedded'] for f in fonts.values()),
            'text_outside_page':overflow,'links':links,'links_checked':len(links),
            'invalid_link_count':sum(not l['valid'] for l in links),
            'external_link_contents_verified':False,
            'contact_sheets':contact,'human_visual_inspection_record':None,
            'mathematical_correctness_inferred':False,'publication_approved':False}
    (output/'audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['page_count','all_pages_rendered','all_fonts_embedded','invalid_link_count']},sort_keys=True))
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('pdf',type=Path);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    audit(a.pdf,a.output)
