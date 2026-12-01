"""Editorial coverage contracts independent of PDF builds and Lean reports."""
from contextlib import redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import build_coverage as coverage
import build_reference_inventory as references


CONTENT = r"""\section{Evolution}
\begin{remark}The state contains the data used to specify a motion.\end{remark}
\begin{definition}[Model]A model supplies its chosen evolution law.\end{definition}
\begin{remark}The law is supplied independently of a chosen motion.\end{remark}
\begin{remark}The admitted states specify the domain of that law.\end{remark}
\begin{theorem}[Unique motion]Each admitted initial state has one local motion.\end{theorem}
\begin{example}[Free particle]The acceleration vanishes.\end{example}
\begin{remark}The initial velocity determines the resulting straight line.\end{remark}
"""


class EditorialFixture(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.write('paper/aocm.tex', r"""\input{content}
\input{sections/technical-support}
\input{sections/context}
\bibliography{sections/references}
""")
        self.write('paper/content.tex', CONTENT)
        self.write('paper/sections/technical-support.tex', r"""\section{Auxiliary facts}
\begin{proposition}[Auxiliary identity]The identity preserves the state.\end{proposition}
""")
        self.write('paper/sections/context.tex', r"""\section{Scope}
\label{scope:motivation}
This passage explains which mechanical data are used to determine a motion.
\cite{smith2020}\cite[Section 2]{lee2021}
% A reading note is not an active citation: \cite{unused2022}.
""")
        self.write('paper/sections/references.bib', '\n'.join(
            '@book{' + key + ', author={Example, A.}, title={A source}, year={2020}}'
            for key in ('smith2020', 'lee2021', 'unused2022')))
        self.topics = {
            'categories': [{'id': 'dynamics', 'title': 'Dynamics'},
                           {'id': 'history', 'title': 'History'}],
            'importanceScale': {'core': 3, 'important': 2, 'specialized': 1},
            'items': [{
                'id': 'motion', 'category': 'dynamics', 'title': 'Motion',
                'aliases': ['Evolution'], 'qualification': 'Local motion.',
                'importance': 'core', 'leanDeclarations': ['Example.motion'],
                'locations': [
                    {'block': 'Model'},
                    {'block': 'Free particle'},
                    {'block': 'Auxiliary identity'},
                    {'remark': {'section': 'Evolution', 'index': 1}},
                    {'remark': {'after': 'Model', 'index': 2}},
                    {'sourceLabel': 'scope:motivation', 'code': 'context:scope',
                     'title': 'Scope of the model'},
                ],
            }, {
                'id': 'future', 'category': 'history', 'title': 'Future topic',
                'aliases': [], 'qualification': '', 'importance': 'specialized',
                'locations': [],
            }],
        }
        self.reference_sources = {
            'categoryIds': ['dynamics', 'history'],
            'items': [self.reference(key) for key in ('smith2020', 'lee2021')],
        }
        self.save_sources()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def save_sources(self):
        self.write(coverage.SOURCE, json.dumps(self.topics))
        self.write(references.INVENTORY, json.dumps(self.reference_sources))

    @staticmethod
    def reference(key):
        return {
            'key': key, 'contribution': 'States a mechanical principle.',
            'use': 'Explains the model assumptions.', 'passage': 'Section 2.',
            'categories': ['dynamics'],
            'links': [{'label': 'Source', 'url': 'https://example.invalid/source'}],
        }

    def publication(self):
        """Supply page metadata at the boundary; no PDF or reports are created."""
        rows, _ = coverage.block_inventory(self.root)
        blocks = {row['id']: {**row, 'page': 3 + i,
                              'destination': 'block.' + row['id']}
                  for i, row in enumerate(rows)}
        remark_pages = {key: 7 for key in coverage.remark_selectors(self.root)}
        inventory = (None, blocks, remark_pages, '')
        labels = {'scope:motivation': {'page': 1, 'destination': 'scope'}}
        # Physical-page validation has its own tests. This suite tests conversion
        # from authored selectors, with page resolution and output hashing isolated.
        with patch.object(coverage, 'paper_locations', return_value=(None, labels)), \
                patch.object(coverage, 'validate_locations'), \
                patch.object(Path, 'read_bytes', return_value=b'build fixture'):
            result = coverage.refresh(self.topics, inventory, self.root)
        return result, inventory

    def check_generated_topics(self, data, inventory):
        """Exercise the check command's source comparison with no derived files."""
        generated = deepcopy(data)
        generated['manifest'] = {}
        read_text = Path.read_text
        source_validation = coverage.validate_sources
        projection = coverage.editorial_inventory

        def read(path, *args, **kwargs):
            if path == self.root / coverage.OUTPUT:
                return json.dumps(generated)
            return read_text(path, *args, **kwargs)

        with patch.object(coverage, 'ROOT', self.root), \
                patch.object(coverage, 'validate_sources',
                             side_effect=lambda: source_validation(self.root)), \
                patch.object(coverage, 'checked_inventory', return_value=inventory), \
                patch.object(coverage, 'validate_locations', return_value=0), \
                patch.object(coverage, 'editorial_inventory',
                             side_effect=lambda value, blocks:
                             projection(value, blocks, self.root)), \
                patch.object(Path, 'read_text', read), \
                patch.object(sys, 'argv', ['build_coverage.py', '--check']), \
                redirect_stdout(io.StringIO()):
            coverage.main()


class TopicSourceTests(EditorialFixture):
    def test_sources_need_no_pdf_audit_or_generated_inventory(self):
        with patch.object(coverage, 'PdfReader', side_effect=AssertionError('PDF read')), \
                patch.object(references, 'PdfReader', side_effect=AssertionError('PDF read')):
            self.assertEqual(coverage.validate_sources(self.root), self.topics)
            self.assertEqual(references.validate_sources(self.root), self.reference_sources)
        for name in ('output', 'formalization', 'coverage/generated', 'tmp'):
            self.assertFalse((self.root / name).exists(), name)

    def test_authored_selectors_survive_new_section_and_block_numbers(self):
        before, _ = self.publication()
        self.write('paper/content.tex', r"""\section{Preliminaries}
\begin{definition}[Preliminary datum]An auxiliary datum.\end{definition}
""" + CONTENT)
        self.assertEqual(coverage.validate_sources(self.root), self.topics)
        after, inventory = self.publication()
        self.assertEqual(before['items'][0]['locations'][0]['code'], 'm:1.1')
        self.assertEqual(after['items'][0]['locations'][0]['code'], 'm:2.1')
        self.assertEqual(after['items'][0]['locations'][1]['code'], 'm:2.ex1')
        self.assertEqual(after['items'][0]['locations'][2]['code'], 'm:A.1')
        self.assertEqual(coverage.editorial_inventory(after, inventory[1], self.root),
                         self.topics)

    def test_unknown_block_is_rejected_before_publication(self):
        self.topics['items'][0]['locations'] = [{'block': 'Missing theorem'}]
        self.save_sources()
        with self.assertRaisesRegex(ValueError, 'Unknown block title'):
            coverage.validate_sources(self.root)

    def test_deleted_named_block_cannot_keep_its_coverage(self):
        self.write('paper/content.tex', CONTENT.replace(
            r'\begin{example}[Free particle]The acceleration vanishes.\end{example}', ''))
        with self.assertRaisesRegex(ValueError, 'Unknown block title: Free particle'):
            coverage.validate_sources(self.root)

    def test_duplicate_block_titles_cannot_select_arbitrary_evidence(self):
        self.write('paper/content.tex', CONTENT +
                   r'\begin{definition}[Model]Another object.\end{definition}')
        with self.assertRaisesRegex(ValueError, 'unambiguous block titles'):
            coverage.validate_sources(self.root)

    def test_remarks_are_relative_to_named_parent_and_occurrence(self):
        selectors = coverage.remark_selectors(self.root)
        self.assertEqual(selectors['1.r1'], {'section': 'Evolution', 'index': 1})
        self.assertEqual(selectors['1.r2'], {'after': 'Model', 'index': 1})
        self.assertEqual(selectors['1.r3'], {'after': 'Model', 'index': 2})
        self.assertEqual(selectors['1.r4'], {'after': 'Free particle', 'index': 1})
        data, _ = self.publication()
        self.assertEqual(data['items'][0]['locations'][4]['code'], 'm:1.r3')

    def test_missing_remark_occurrence_is_rejected(self):
        self.topics['items'][0]['locations'] = [{'remark': {'after': 'Model', 'index': 3}}]
        self.save_sources()
        with self.assertRaisesRegex(ValueError, '[Rr]emark selector'):
            coverage.validate_sources(self.root)

    def test_ambiguous_section_remark_is_rejected_without_pdf(self):
        self.write('paper/content.tex', CONTENT + r"""\section{Evolution}
\begin{remark}This is a different section with the same name.\end{remark}
""")
        with self.assertRaisesRegex(ValueError, '[Rr]emark selector'):
            coverage.validate_sources(self.root)

    def test_missing_context_prose_is_rejected(self):
        self.write('paper/sections/context.tex', r'\label{scope:motivation}')
        with self.assertRaisesRegex(ValueError, 'No prose following context label'):
            coverage.validate_sources(self.root)

    def test_generated_fields_do_not_belong_to_editorial_sources(self):
        self.topics['items'][0]['locations'][0]['url'] = 'output/pdf/aocm.pdf#page=3'
        self.save_sources()
        with self.assertRaisesRegex(ValueError, 'Unexpected context source fields'):
            coverage.validate_sources(self.root)

    def test_generated_check_preserves_all_authored_evidence(self):
        generated, inventory = self.publication()
        self.check_generated_topics(generated, inventory)
        for change in ('remove_location', 'remove_topic', 'remove_lean_declaration'):
            with self.subTest(change=change):
                stale = deepcopy(generated)
                if change == 'remove_location':
                    stale['items'][0]['locations'].pop()
                elif change == 'remove_topic':
                    stale['items'].pop()
                else:
                    stale['items'][0]['leanDeclarations'] = []
                with self.assertRaisesRegex(ValueError, 'editorial evidence'):
                    self.check_generated_topics(stale, inventory)


class ReferenceSourceTests(EditorialFixture):
    def test_active_citations_define_reference_keys_not_bib_file_contents(self):
        data = references.validate_sources(self.root)
        self.assertEqual({item['key'] for item in data['items']}, {'smith2020', 'lee2021'})

    def test_missing_extra_and_duplicate_cited_entries_are_rejected(self):
        original = deepcopy(self.reference_sources['items'])
        for entries in (original[:1], original + [self.reference('unused2022')],
                        original + [deepcopy(original[0])]):
            with self.subTest(keys=[entry['key'] for entry in entries]):
                self.reference_sources['items'] = entries
                self.save_sources()
                with self.assertRaisesRegex(ValueError, 'all cited works exactly once'):
                    references.validate_sources(self.root)

    def test_cited_source_must_exist_in_bibliography(self):
        path = self.root / references.BIB
        path.write_text(path.read_text().replace('smith2020', 'uncited2020'))
        with self.assertRaisesRegex(ValueError, 'absent from BibTeX'):
            references.validate_sources(self.root)

    def test_reference_source_accepts_only_curated_fields_and_key(self):
        for field, value in [('number', 7), ('citedPages', [3]),
                             ('bibliography', {'url': 'output/pdf/aocm.pdf#page=3'}),
                             ('title', 'A source')]:
            with self.subTest(field=field):
                source = deepcopy(self.reference_sources)
                source['items'][0][field] = value
                self.write(references.INVENTORY, json.dumps(source))
                with self.assertRaisesRegex(ValueError, 'Unexpected reference source fields'):
                    references.validate_sources(self.root)

    def test_reference_descriptions_and_topic_categories_are_required(self):
        for field, value, message in [('use', ' ', 'Empty reference description'),
                                      ('categories', ['unknown'], 'Invalid reference categories')]:
            with self.subTest(field=field):
                source = deepcopy(self.reference_sources)
                source['items'][0][field] = value
                self.write(references.INVENTORY, json.dumps(source))
                with self.assertRaisesRegex(ValueError, message):
                    references.validate_sources(self.root)

    def test_reference_taxonomy_must_match_topic_source(self):
        self.reference_sources['categoryIds'] = ['dynamics']
        self.save_sources()
        with self.assertRaisesRegex(ValueError, 'taxonomy differs'):
            references.validate_sources(self.root)

    def test_generated_references_cannot_drop_or_change_curated_evidence(self):
        original = {**deepcopy(self.reference_sources), 'manifest': {}}
        source_validation = references.validate_sources
        read_text = Path.read_text

        def check(data):
            def read(path, *args, **kwargs):
                if path == self.root / references.OUTPUT:
                    return json.dumps(data)
                return read_text(path, *args, **kwargs)

            with patch.object(references, 'ROOT', self.root), \
                    patch.object(references, 'validate_sources',
                                 side_effect=lambda: source_validation(self.root)), \
                    patch.object(references, 'refreshed', return_value=data), \
                    patch.object(Path, 'read_text', read), \
                    patch.object(sys, 'argv', ['build_reference_inventory.py', '--check']), \
                    redirect_stdout(io.StringIO()):
                references.main()

        check(original)
        for change in ('remove_reference', 'remove_passage', 'alter_use'):
            with self.subTest(change=change):
                stale = deepcopy(original)
                if change == 'remove_reference':
                    stale['items'].pop()
                elif change == 'remove_passage':
                    del stale['items'][0]['passage']
                else:
                    stale['items'][0]['use'] = 'An unreviewed different claim.'
                with self.assertRaisesRegex(ValueError, 'editorial source'):
                    check(stale)


if __name__ == '__main__':
    unittest.main()
