#!/usr/bin/env python3
"""Refresh or check coverage locations in the complete manuscript."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import unicodedata

from pypdf import PdfReader
from build_formalization_status import paper_locations, inventory as block_inventory
from paper_validation import check_manifest, paper_sources

ROOT = Path(__file__).resolve().parents[1]
PDF_PATH = 'output/pdf/aocm.pdf'
SOURCE = 'coverage/topics.json'
OUTPUT = 'coverage/generated/topics.json'


def normalized(text):
    return re.sub('[^a-z0-9]', '', unicodedata.normalize('NFKD', text).lower())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def remark_selectors(root=ROOT):
    """Identify remarks relative to authored headings, independently of numbering."""
    token = re.compile(r'\\section\{([^}]+)\}|'
                       r'\\begin\{(definition|proposition|theorem|corollary|example|remark)\}'
                       r'(?:\[([^]]+)\])?(.*?)\\end\{\2\}', re.S)
    result = {}
    for filename, appendix in [('paper/content.tex', False),
                              ('paper/sections/technical-support.tex', True)]:
        section = 0
        for match in token.finditer((root / filename).read_text()):
            heading, kind, title, _ = match.groups()
            if heading:
                section += 1
                key = chr(64 + section) if appendix else str(section)
                count = occurrence = 0
                parent = {'section': heading}
            elif kind == 'remark':
                count += 1
                occurrence += 1
                result[f'{key}.r{count}'] = {**parent, 'index': occurrence}
            else:
                parent = {'after': title}
                occurrence = 0
    return result


def validate_sources(root=ROOT):
    """Validate editorial coverage without a PDF, audit, or generated inventory."""
    data = json.loads((root / SOURCE).read_text())
    require(set(data) == {'categories', 'importanceScale', 'items'}, 'Unexpected coverage source fields')
    categories = {c['id'] for c in data['categories']}
    require(len(categories) == len(data['categories']), 'Duplicate coverage categories')
    rows, _ = block_inventory(root)
    titles = {row['title'] for row in rows}
    require(len(titles) == len(rows), 'Coverage requires unambiguous block titles')
    remarks = list(remark_selectors(root).values())
    source = '\n'.join(p.read_text() for p in paper_sources(root) if p.suffix == '.tex')
    seen = set()
    for item in data['items']:
        required = {'id', 'category', 'title', 'aliases', 'qualification', 'importance', 'locations'}
        require(required <= set(item) <= required | {'leanDeclarations'}, 'Unexpected topic source fields')
        require(item['id'] not in seen, 'Duplicate coverage topic: ' + item['id'])
        seen.add(item['id'])
        require(item['category'] in categories, 'Unknown coverage category: ' + item['id'])
        require(item['importance'] in {'core', 'important', 'specialized'}, 'Unknown importance: ' + item['id'])
        for location in item['locations']:
            if set(location) == {'block'}:
                require(location['block'] in titles, 'Unknown block title: ' + location['block'])
            elif set(location) == {'remark'}:
                require(remarks.count(location['remark']) == 1,
                        'Missing or ambiguous remark selector: ' + str(location))
            else:
                require(set(location) == {'sourceLabel', 'code', 'title'}, 'Unexpected context source fields')
                context_excerpt(source, location['sourceLabel'])
    return data


def editorial_inventory(data, blocks, root=ROOT):
    """Recover the editorial evidence, discarding only generated locations."""
    result = {key: deepcopy(data[key]) for key in ('categories', 'importanceScale', 'items')}
    remarks = remark_selectors(root)
    for item in result['items']:
        locations = []
        for location in item['locations']:
            if location['blockType'] == 'Context':
                locations.append({key: location[key] for key in ('sourceLabel', 'code', 'title')})
            elif location['blockType'] == 'Remark':
                locations.append({'remark': remarks[location['code'].removeprefix('m:')]})
            else:
                locations.append({'block': blocks[location['code'].removeprefix('m:')]['title']})
        item['locations'] = locations
    return result


def remark_pages(pdf, root=ROOT):
    """Locate unnumbered remarks by source order and distinctive printed prose."""
    pages = [page.extract_text() for page in pdf.pages]
    rendered = [(number, text) for number, page in enumerate(pages, 1)
                for text in page.split('Remark.')[1:]]
    source = []
    token = re.compile(r'\\section\{([^}]+)\}|\\begin\{remark\}(.*?)\\end\{remark\}', re.S)
    for filename, appendix in [('paper/content.tex', False),
                              ('paper/sections/technical-support.tex', True)]:
        section = 0
        for match in token.finditer((root / filename).read_text()):
            heading, body = match.groups()
            if heading:
                section += 1
                key = chr(64 + section) if appendix else str(section)
                count = 0
            else:
                count += 1
                source.append((f'{key}.r{count}', body))
    require(len(source) == len(rendered), 'Source/PDF remark counts differ')
    result = {}
    for (key, body), (page, printed) in zip(source, rendered):
        body = re.sub(r'\\label\{[^}]+\}|\\phantomsection\b', '', body)
        fragments = re.findall(r"[A-Za-z][A-Za-z\s,;:'’—–.\-]{35,}", body)[:3]
        if not fragments:
            # A short introduction may be followed entirely by displayed mathematics.
            fragments = re.findall(r"[A-Za-z][A-Za-z\s,;:'’—–.\-]{20,}", body)[:3]
        text = normalized(printed + (pages[page] if page < len(pages) else ''))
        require(fragments and all(normalized(part) in text for part in fragments),
                f'Remark text or order differs: {key}')
        result[key] = page
    return result


def remark_titles(root=ROOT):
    """Describe each remark using its current source heading or preceding block."""
    token = re.compile(r'\\section\{([^}]+)\}|'
                       r'\\begin\{(definition|proposition|theorem|corollary|example|remark)\}'
                       r'(?:\[([^]]+)\])?')
    result = {}
    for filename, appendix in [('paper/content.tex', False),
                              ('paper/sections/technical-support.tex', True)]:
        section = 0
        for match in token.finditer((root / filename).read_text()):
            heading, kind, title = match.groups()
            if heading:
                section += 1
                key = chr(64 + section) if appendix else str(section)
                count = number = 0
                parent = f'in {heading}'
            elif kind == 'remark':
                count += 1
                result[f'{key}.r{count}'] = f'Remark {parent}'
            else:
                if kind != 'example':
                    number += 1
                label = kind.title() + (f' {key}.{number}' if kind != 'example' else '')
                parent = f'after {label} — {title}'
    return result


def context_excerpt(source, label):
    marker = '\\label{' + label + '}'
    require(source.count(marker) == 1, f'Missing or repeated source label: {label}')
    following = source.split(marker, 1)[1]
    metadata = (r'\\label\{[^}]+\}|\\phantomsection\b|\\leavevmode\b|'
                r'%[^\n]*(?:\n|$)|'
                r'\\addcontentsline\{[^}]*\}\{[^}]*\}\{[^}]*\}')
    following = re.sub(r'^\s*(?:(?:' + metadata + r')\s*)*', '', following)
    paragraph = re.split(r'\n\s*\n|\\(?:sub)*section\*?\{', following, maxsplit=1)[0]
    paragraph = re.sub(r'\\cite[A-Za-z]*\*?(?:\s*\[[^]]*\])*\s*\{[^}]*\}', '\0', paragraph)
    paragraph = re.sub(r'\\\(.*?\\\)|\\\[.*?\\\]|\$[^$]*\$', '\0', paragraph, flags=re.S)
    fragments = [part for part in re.findall(r"[A-Za-z][A-Za-z\s,;:'’—–.\-]{19,}", paragraph)
                 if len(normalized(part)) >= 18]
    require(fragments, f'No prose following context label: {label}')
    fragment = re.sub(r'\s+', ' ', fragments[0]).strip()
    return fragment if len(fragment) <= 80 else fragment[:80].rsplit(' ', 1)[0]


def checked_inventory(root=ROOT):
    check_manifest(root)
    pdf = PdfReader(root / PDF_PATH)
    status = json.loads((root / 'formalization/status.json').read_text())
    require(status['edition'] == 'aocm.pdf', 'Status uses a partial manuscript')
    for name, expected in status['paperHashes'].items():
        require(hashlib.sha256((root / name).read_bytes()).hexdigest() == expected,
                f'Stale formalization page map: {name}')
    source = '\n'.join(path.read_text() for path in paper_sources(root) if path.suffix == '.tex')
    return pdf, {block['id']: block for block in status['blocks']}, remark_pages(pdf, root), source


def validate_locations(data, inventory):
    pdf, blocks, remarks, source = inventory
    page_text = []
    for number, page in enumerate(pdf.pages, 1):
        text = page.extract_text()
        # A paragraph may continue after the manuscript's printed page number.
        text = re.sub(rf'\n\s*{number}\s*$', '', text)
        page_text.append(normalized(text))
    titles = remark_titles()
    count = 0
    for item in data['items']:
        for location in item['locations']:
            code, kind = location['code'], location['blockType']
            match = re.fullmatch(re.escape(PDF_PATH) + r'#page=([1-9][0-9]*)', location['url'])
            require(match, f'Noncanonical paper URL: {code}')
            page = int(match[1])
            require(page <= len(pdf.pages), f'Paper page is out of range: {code}')
            if kind == 'Remark':
                require(code.startswith('m:') and remarks.get(code[2:]) == page,
                        f'Incorrect remark page: {code}')
                require('anchor' not in location, f'Remark has an unverified anchor: {code}')
                require(location['title'] == titles[code[2:]], f'Stale remark title: {code}')
            else:
                anchor = location.get('anchor')
                require(anchor in pdf.named_destinations, f'Missing PDF destination: {code}')
                require(pdf.get_destination_page_number(pdf.named_destinations[anchor]) + 1 == page,
                        f'Destination/page mismatch: {code}')
                if kind == 'Context':
                    excerpt = context_excerpt(source, location['sourceLabel'])
                    current = page_text[page - 1]
                    following = page_text[page] if page < len(page_text) else ''
                    start = (current + following).find(normalized(excerpt))
                    require(0 <= start < len(current),
                            f'Context prose absent from target page: {code}')
                else:
                    block = blocks.get(code.removeprefix('m:'))
                    require(code.startswith('m:') and block is not None, f'Unknown formal block: {code}')
                    require((kind, page, anchor) == (block['type'], block['page'], block['destination']),
                            f'Incorrect formal block location: {code}')
                    label = block['type'] + (' ' + block['id'] if block['type'] != 'Example' else '')
                    require(location['label'] == label and
                            location['title'] == f"Paper (content): {label} — {block['title']}",
                            f'Stale formal block name or number: {code}')
            count += 1
    return count


def refresh(data, inventory, root=ROOT):
    result = deepcopy(data)
    _, blocks, remarks, _ = inventory
    _, labels = paper_locations(root)
    titles = remark_titles(root)
    by_title = {block['title']: block for block in blocks.values()}
    selectors = remark_selectors(root)
    for item in result['items']:
        locations = []
        for selector in item['locations']:
            if 'sourceLabel' in selector:
                location = {**selector, 'blockType': 'Context', 'label': 'Context'}
                target = labels[location['sourceLabel']]
                page = target['page']
                location['anchor'] = target['destination']
            elif 'remark' in selector:
                matches = [key for key, value in selectors.items() if value == selector['remark']]
                require(len(matches) == 1, 'Ambiguous remark selector: ' + str(selector))
                key = matches[0]
                page = remarks[key]
                location = {'code': 'm:' + key, 'blockType': 'Remark',
                            'label': 'Remark', 'title': titles[key]}
            else:
                block = by_title[selector['block']]
                page = block['page']
                label = block['type'] + (' ' + block['id'] if block['type'] != 'Example' else '')
                location = {'code': 'm:' + block['id'], 'anchor': block['destination'],
                            'blockType': block['type'], 'label': label,
                            'title': f"Paper (content): {label} — {block['title']}"}
            location['url'] = f'{PDF_PATH}#page={page}'
            locations.append(location)
        item['locations'] = locations
    used_types = {location['blockType'] for item in result['items']
                  for location in item['locations']}
    result['blockTypes'] = [kind for kind in
                            ['Definition', 'Proposition', 'Theorem', 'Corollary',
                             'Example', 'Remark', 'Context'] if kind in used_types]
    paths = {str(path.relative_to(root)) for path in paper_sources(root)}
    paths |= {SOURCE, PDF_PATH, 'formalization/status.json', 'scripts/build_coverage.py',
              'scripts/build_formalization_status.py'}
    result['manifest'] = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                          for name in sorted(paths)}
    validate_locations(result, inventory)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='check the distributed PDF; no TeX build required')
    args = parser.parse_args()
    path = ROOT / OUTPUT
    sources = validate_sources()
    inventory = checked_inventory()
    if not args.check:
        data = refresh(sources, inventory)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')
    else:
        data = json.loads(path.read_text())
    for name, expected in data['manifest'].items():
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected,
                f'Stale coverage input: {name}')
    count = validate_locations(data, inventory)
    require(editorial_inventory(data, inventory[1]) == sources,
            'Generated coverage differs from its editorial evidence')
    print(f'Coverage verified: {len(data["items"])} topics; {count} locations in aocm.pdf.')


if __name__ == '__main__':
    main()
