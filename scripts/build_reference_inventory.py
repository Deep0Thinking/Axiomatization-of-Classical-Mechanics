#!/usr/bin/env python3
"""Build or verify the public Coverage reference inventory against the manuscript.

Editorial fields are maintained in coverage/references.json. A refresh requires
the current paper build; checking a distributed inventory needs no TeX tools or
temporary build files. No private research files are read.
"""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import unicodedata

from pypdf import PdfReader
from paper_validation import check_manifest

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = 'coverage/references.json'
OUTPUT = 'coverage/generated/references.json'
PDF = 'output/pdf/aocm.pdf'
BIB = 'paper/sections/references.bib'
CURATED = {'contribution', 'use', 'passage', 'categories', 'links'}
DERIVED = {'key', 'id', 'number', 'title', 'citation', 'authors', 'year',
           'bibliography', 'citedPages'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def group(text, offset):
    while offset < len(text) and text[offset].isspace():
        offset += 1
    require(offset < len(text) and text[offset] == '{', 'Expected a TeX group')
    start, depth = offset + 1, 1
    offset += 1
    while offset < len(text):
        if text[offset] == '\\':
            offset += 2
            continue
        if text[offset] == '{':
            depth += 1
        elif text[offset] == '}':
            depth -= 1
            if not depth:
                return text[start:offset], offset + 1
        offset += 1
    raise ValueError('Unclosed TeX group')


def plain_tex(text):
    """Decode the bibliography's text subset, rejecting unknown commands."""
    output, offset = [], 0
    accents = {"'": '\u0301', '`': '\u0300', '"': '\u0308', '~': '\u0303', '^': '\u0302', 'c': '\u0327'}
    while offset < len(text):
        char = text[offset]
        if char == '{':
            body, offset = group(text, offset)
            output.append(plain_tex(body))
        elif char == '\\':
            offset += 1
            command = re.match(r'[A-Za-z]+', text[offset:])
            name = command[0] if command else text[offset:offset + 1]
            offset += len(name)
            require(name, 'Trailing TeX escape')
            if name in accents:
                if name.isalpha():
                    while text[offset:offset + 1].isspace():
                        offset += 1
                if text[offset:offset + 1] == '{':
                    letter, offset = group(text, offset)
                else:
                    letter, offset = text[offset:offset + 1], offset + 1
                require(len(letter) == 1, 'Unsupported accent argument')
                output.append(unicodedata.normalize('NFC', letter + accents[name]))
            elif name in ('em', 'it', 'rm'):
                continue
            elif name in ('emph', 'textit', 'textnormal'):
                body, offset = group(text, offset)
                output.append(plain_tex(body))
            elif name in '&%_#$':
                output.append(name)
            elif name == ',':
                output.append(' ')
            else:
                raise ValueError('Unsupported bibliography command: ' + name)
        elif text.startswith('---', offset):
            output.append('—'); offset += 3
        elif text.startswith('--', offset):
            output.append('–'); offset += 2
        else:
            require(char != '}', 'Unexpected TeX brace')
            output.append(' ' if char == '~' or char.isspace() else char)
            offset += 1
    return re.sub(r'\s+', ' ', ''.join(output)).strip()


def bib_records(path):
    text, records, cursor = path.read_text(), {}, 0
    for match in re.finditer(r'@(\w+)\s*\{', text):
        if match.start() < cursor:
            continue
        body, cursor = group(text, match.end() - 1)
        key, fields = body.split(',', 1)
        record, pos = {}, 0
        while pos < len(fields):
            item = re.match(r'[\s,]*(\w+)\s*=\s*', fields[pos:])
            if not item:
                require(not fields[pos:].strip(' \n\t,'), 'Invalid BibTeX field: ' + key)
                break
            name = item[1].lower()
            pos += item.end()
            if fields[pos:pos + 1] == '{':
                value, pos = group(fields, pos)
            else:
                end = fields.find(',', pos)
                end = len(fields) if end == -1 else end
                value, pos = fields[pos:end].strip().strip('"'), end
            record[name] = value
        require(key not in records, 'Duplicate bibliography key: ' + key)
        records[key] = record
    return records


def active_sources(root):
    paths = set()

    def visit(path):
        if path in paths:
            return
        paths.add(path)
        if path.suffix != '.tex':
            return
        source = re.sub(r'(?<!\\)%[^\n]*', '', path.read_text())
        for command, names in re.findall(r'\\(input|include|bibliography)\s*\{([^}]+)\}', source):
            for name in names.split(','):
                child = root / 'paper' / name.strip()
                if not child.suffix:
                    child = child.with_suffix('.bib' if command == 'bibliography' else '.tex')
                visit(child)

    visit(root / 'paper/aocm.tex')
    return paths


def validate_sources(root=ROOT):
    """Check reviewed reference descriptions without generated paper outputs."""
    data = json.loads((root / INVENTORY).read_text())
    require(set(data) == {'categoryIds', 'items'}, 'Unexpected reference source fields')
    paths = active_sources(root)
    source = '\n'.join(re.sub(r'(?<!\\)%[^\n]*', '', p.read_text())
                       for p in paths if p.suffix == '.tex')
    cited = {key.strip() for part in re.findall(
        r'\\cite[A-Za-z]*\*?(?:\s*\[[^]]*\])*\s*\{([^}]+)\}', source)
        for key in part.split(',')}
    records = {item['key']: item for item in data['items']}
    require(len(records) == len(data['items']) and set(records) == cited,
            'Reference information must match all cited works exactly once')
    require(cited <= set(bib_records(root / BIB)), 'Cited reference absent from BibTeX')
    categories = {c['id'] for c in json.loads((root / 'coverage/topics.json').read_text())['categories']}
    require(set(data['categoryIds']) == categories, 'Reference taxonomy differs from topics')
    for key, item in records.items():
        require(set(item) == CURATED | {'key'}, 'Unexpected reference source fields: ' + key)
        require(all(isinstance(item[k], str) and item[k].strip()
                    for k in ('contribution', 'use', 'passage')), 'Empty reference description: ' + key)
        require(item['categories'] and set(item['categories']) <= categories,
                'Invalid reference categories: ' + key)
        for link in item['links']:
            require(set(link) == {'label', 'url'} and link['label'] and
                    link['url'].startswith(('https://', 'http://')), 'Invalid reference link: ' + key)
    return data


def normalized(text):
    return re.sub(r'[^a-z0-9]', '', unicodedata.normalize('NFKD', text).lower())


def split_names(text, separator):
    parts, start, offset, depth = [], 0, 0, 0
    while offset < len(text):
        if text[offset] == '\\':
            offset += 2
            continue
        if not depth and (match := re.match(separator, text[offset:])):
            parts.append(text[start:offset].strip())
            offset += match.end()
            start = offset
            continue
        depth += (text[offset] == '{') - (text[offset] == '}')
        offset += 1
    return parts + [text[start:].strip()]


def paper_inventory(root):
    check_manifest(root)
    paths = active_sources(root)
    source = '\n'.join(re.sub(r'(?<!\\)%[^\n]*', '', p.read_text()) for p in paths if p.suffix == '.tex')
    keys = {key.strip() for part in re.findall(r'\\cite[A-Za-z]*\*?(?:\s*\[[^]]*\])*\s*\{([^}]+)\}', source) for key in part.split(',')}
    pdf = PdfReader(root / PDF)
    destinations = {name[5:]: dest for name, dest in pdf.named_destinations.items() if name.startswith('cite.')}
    require(keys == set(destinations), 'Active citations and PDF bibliography differ')
    ordered = sorted(keys, key=lambda key: (pdf.get_destination_page_number(destinations[key]), -float(destinations[key]['/Top'])))
    first_page = min(pdf.get_destination_page_number(dest) for dest in destinations.values())
    text = '\n'.join(re.sub(r'\n' + str(i + 1) + r'\s*$', '', pdf.pages[i].extract_text()) for i in range(first_page, len(pdf.pages)))
    printed = list(re.finditer(r'^\[(\d+)\]\s*', text, re.M))
    require([int(m[1]) for m in printed] == list(range(1, len(keys) + 1)), 'Unexpected PDF bibliography numbering')
    entries = {key: normalized(text[printed[i].end():printed[i + 1].start() if i + 1 < len(printed) else len(text)]) for i, key in enumerate(ordered)}
    pages = {key: set() for key in keys}
    for i, page in enumerate(pdf.pages, 1):
        for annotation in page.get('/Annots', []):
            annotation = annotation.get_object()
            target = annotation.get('/Dest') or annotation.get('/A', {}).get('/D')
            if isinstance(target, str) and target.startswith('cite.'):
                require(target[5:] in pages, 'Unknown PDF citation target')
                pages[target[5:]].add(i)
    require(all(pages.values()), 'Reference without a citation in the manuscript')
    bibliography = bib_records(root / BIB)
    require(keys <= set(bibliography), 'Cited reference absent from BibTeX')
    return ordered, destinations, entries, pages, bibliography, pdf, paths


def bbl_citations(root, ordered):
    bbl = (root / 'tmp/pdfs/aocm.bbl').read_text()
    aux = (root / 'tmp/pdfs/aocm.aux').read_text()
    labels = dict(re.findall(r'\\bibcite\{([^}]+)\}\{(\d+)\}', aux))
    require(labels == {key: str(i) for i, key in enumerate(ordered, 1)}, 'Rebuild the paper: AUX numbering differs')
    matches = list(re.finditer(r'\\bibitem\{([^}]+)\}', bbl))
    require([m[1] for m in matches] == ordered, 'Rebuild the paper: BBL order differs')
    citations = {}
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else bbl.index(r'\end{thebibliography}', match.end())
        parts = [plain_tex(part.strip()) for part in bbl[match.end():end].split(r'\newblock')
                 if part.strip() and not re.match(r'(?:URL:|\\(?:url|href)\b)', part.strip())]
        citations[match[1]] = ' '.join(parts)
    return citations


def refreshed(data, root=ROOT, check=False):
    ordered, destinations, printed, pages, bibliography, pdf, paths = paper_inventory(root)
    require(set(data) == {'categoryIds', 'items', 'manifest'}, 'Unexpected reference inventory fields')
    records = {item['key']: item for item in data['items']}
    require(len(records) == len(data['items']) and set(records) == set(ordered), 'Reference information must match all cited works exactly once')
    categories = set(data['categoryIds'])
    require(len(categories) == len(data['categoryIds']) and all(re.fullmatch(r'[a-z]+', category) for category in categories), 'Invalid category identifiers')
    if (root / 'coverage/topics.json').exists():
        expected = {c['id'] for c in json.loads((root / 'coverage/topics.json').read_text())['categories']}
        require(categories == expected, 'Reference taxonomy differs from topic coverage')
    citations = None if check else bbl_citations(root, ordered)
    result = []
    for number, key in enumerate(ordered, 1):
        item = deepcopy(records[key])
        require(set(item) == CURATED | DERIVED, 'Unexpected reference fields: ' + key)
        require(all(isinstance(item[field], str) and item[field].strip() for field in ('contribution', 'use', 'passage')), 'Empty reference description: ' + key)
        require(isinstance(item['categories'], list) and item['categories'] and len(set(item['categories'])) == len(item['categories']) and set(item['categories']) <= categories, 'Invalid reference categories: ' + key)
        require(isinstance(item['links'], list), 'Invalid source links: ' + key)
        for link in item['links']:
            require(set(link) == {'label', 'url'} and isinstance(link['label'], str) and link['label'] and isinstance(link['url'], str) and link['url'].startswith(('https://', 'http://')), 'Invalid source link: ' + key)
        bib = bibliography[key]
        author_names = []
        for author in split_names(bib['author'], r'\s+and\s+'):
            parts = [plain_tex(part) for part in split_names(author, ',')]
            author_names.append(' '.join(reversed(parts)) if len(parts) == 2 else plain_tex(author))
        title, authors, year = plain_tex(bib['title']), '; '.join(author_names), plain_tex(bib.get('year', ''))
        citation = item['citation'] if check else citations[key]
        require(normalized(title) in printed[key], 'Reference title disagrees with the PDF: ' + key)
        require(normalized(citation) in printed[key], 'Reference citation disagrees with the PDF: ' + key)
        page = pdf.get_destination_page_number(destinations[key]) + 1
        item.update(key=key, id='ref-' + key, number=number, title=title, citation=citation,
                    authors=authors, year=year, bibliography={'label': f'Reference [{number}]', 'url': f'{PDF}#page={page}'}, citedPages=sorted(pages[key]))
        result.append(item)
    paths |= {root / PDF, root / INVENTORY, root / 'scripts/build_reference_inventory.py'}
    manifest = {str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest() for path in sorted(paths)}
    return {'categoryIds': data['categoryIds'], 'items': result, 'manifest': manifest}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='verify without modifying files or requiring a TeX build directory')
    args = parser.parse_args()
    path = ROOT / OUTPUT
    source = validate_sources()
    if args.check:
        data = json.loads(path.read_text())
        editorial = {'categoryIds': data['categoryIds'], 'items': [
            {key: value for key, value in item.items() if key in CURATED | {'key'}}
            for item in data['items']]}
        require({x['key']: x for x in editorial['items']} == {x['key']: x for x in source['items']}
                and editorial['categoryIds'] == source['categoryIds'],
                'Generated references differ from their editorial source')
    else:
        data = {'categoryIds': source['categoryIds'], 'manifest': {}, 'items': [
            {**{field: None for field in DERIVED}, **item} for item in source['items']]}
    current = refreshed(data, check=args.check)
    if args.check:
        require(data == current, 'Reference inventory is stale; rebuild the paper and refresh the inventory')
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(current, ensure_ascii=False, indent=2) + '\n')
    print(f"References verified: {len(current['items'])} cited works, manuscript numbering and citation pages.")


if __name__ == '__main__':
    main()
