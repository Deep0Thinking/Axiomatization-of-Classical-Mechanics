"""Regression tests for manuscript prose, background and native reference targets."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
import subprocess
from unittest.mock import patch
from pypdf import PdfWriter
import generate_verso_blueprint as blueprint
from generate_verso_blueprint import Converter
from build_formalization_status import paper_locations
from build_verso_blueprint import source_link_normalizer


class SourceLinkTests(unittest.TestCase):
    def test_cached_source_links_require_matching_committed_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'formalization/AOCM/Model.lean'
            source.parent.mkdir(parents=True)
            source.write_text('namespace AOCM\ndef model := 1\nend AOCM\n')
            def git(*args):
                return subprocess.check_output(['git', *args], cwd=root, stderr=subprocess.DEVNULL, text=True).strip()
            git('init', '--quiet')
            git('config', 'user.email', 'tests@example.invalid')
            git('config', 'user.name', 'Test')
            git('config', 'commit.gpgsign', 'false')
            git('config', 'core.hooksPath', '/dev/null')
            git('remote', 'add', 'origin', 'https://github.com/example/mechanics.git')
            git('add', '.')
            git('commit', '--quiet', '-m', 'Sources')
            revision = git('rev-parse', 'HEAD')
            old = 'https://github.com/example/mechanics/blob/' + 'a' * 40 + '/formalization/AOCM/Model.lean#L2-L3'
            normalize, metadata = source_link_normalizer(root)
            self.assertEqual(normalize(old), old.replace('a' * 40, revision))
            self.assertEqual(metadata['sourceRevision'], revision)
            external = old.replace('example/mechanics', 'example/another-project')
            self.assertEqual(normalize(external), external)
            with self.assertRaisesRegex(AssertionError, 'Invalid source line range'):
                normalize(old.replace('#L2-L3', '#L2-L4'))
            source.write_text('changed source\n')
            normalize, _ = source_link_normalizer(root)
            with self.assertRaisesRegex(AssertionError, 'Commit source changes'):
                normalize(old)


class ManuscriptLocationTests(unittest.TestCase):
    def test_locations_use_complete_pdf_pages_not_printed_aux_numbers(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'tmp/pdfs').mkdir(parents=True)
            (root / 'output/pdf').mkdir(parents=True)
            writer = PdfWriter()
            for _ in range(7):
                writer.add_blank_page(width=100, height=100)
            writer.add_named_destination('section*.69', 3)
            writer.add_named_destination('section*.139', 6)
            writer.write(root / 'output/pdf/aocm.pdf')
            (root / 'tmp/pdfs/aocm.aux').write_text(
                '\\newlabel{atlas:1.ex1}{{1.2}{1}{A \\emph{nested} title}{section*.69}{}}\n'
                '\\newlabel{sec:notation}{{B}{2}{Notation Index}{section*.139}{}}\n')
            _, locations = paper_locations(root)
            self.assertEqual(locations['atlas:1.ex1'], {'page': 4, 'destination': 'section*.69'})
            self.assertEqual(locations['sec:notation'], {'page': 7, 'destination': 'section*.139'})
            self.assertFalse((root / 'output/pdf/content-preview.pdf').exists())
            (root / 'tmp/pdfs/aocm.aux').write_text(
                '\\newlabel{atlas:1.ex1}{{1.2}{1}{Example}{absent.destination}{}}\n')
            with self.assertRaisesRegex(AssertionError, 'No manuscript destination'):
                paper_locations(root)


class ManuscriptQuotationTests(unittest.TestCase):
    def test_heading_accents_match_the_printed_name(self):
        self.assertEqual(blueprint.plain_latex(r'Picard--Lindel\"of'), 'Picard–Lindelöf')
        self.assertEqual(blueprint.plain_latex(r'Poincar\'{e}'), 'Poincaré')

    def setUp(self):
        self.converter = Converter([], [])

    def test_realization_uses_the_joined_unicode_relation(self):
        source = r"\(\mathscr E\realizes\mathscr P\)"
        result = self.converter.text(source)
        self.assertEqual(result, r"$`\mathscr E\mathrel{⤇}\mathscr P`")
        self.assertNotIn(r"\models", result)
        self.assertNotIn(r"\Mapsto", result)

    def test_tex_quotation_is_prose_not_markdown_code(self):
        source = "The name ``Newtonian'' refers to the force--acceleration equation."
        self.assertEqual(
            self.converter.text(source),
            "The name “Newtonian” refers to the force–acceleration equation.",
        )

    def test_math_primes_and_prose_apostrophes_are_preserved(self):
        source = r"Newton's ``force law'' is \(F''(q)\)."
        self.assertEqual(self.converter.text(source), "Newton's “force law” is $`F''(q)`.")

    def test_quotation_can_contain_inline_math(self):
        source = r"Use ``\(F=ma\)'' for Newton's equation."
        self.assertEqual(self.converter.text(source), "Use “$`F=ma`” for Newton's equation.")
        self.assertEqual(self.converter.math_count, 1)

    def test_separate_multiline_quotes_preserve_display_math(self):
        source = "``first\nterm'' and ``second term'':\\[f''(q)=0\\]"
        result = self.converter.text(source)
        self.assertTrue(result.startswith("“first\nterm” and “second term”:"))
        self.assertIn("\n\n$$`f''(q)=0`\n\n", result)
        self.assertEqual(self.converter.math_count, 1)

    def test_unknown_background_reference_is_rejected(self):
        with self.assertRaisesRegex(ValueError, 'Unresolved manuscript reference'):
            self.converter.reference('prereq:missing')


class BackgroundRetentionTests(unittest.TestCase):
    """Exercise complete generation against independent, minimal paper fixtures."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = r'''\section{Mechanical data}
\label{sec:data}
\subsection{Models}
\paragraph*{Geometric conventions.}
\phantomsection\label{sec:connection-operations}\label{prereq:metric-operations}
Keep this explanation, including \(\nabla^g\), before the definition.
See \cite{geometry}.
\Needspace{12\baselineskip}
\begin{definition}[Model]
\label{def:model}
This is the named definition.
\end{definition}
\paragraph*{Differentiation.}
\phantomsection\label{prereq:tangent-map}\label{prereq:tangent-alias}
The pointwise map is \(T_xf:T_xM\to T_{f(x)}N\).
Keep this separate explanation after the definition.
\begin{statementproof}
\begin{proposition}[Model correspondence]
\label{prop:model}
Use \hyperref[prereq:metric-operations]{the metric convention}
and \hyperref[prereq:tangent-map]{the tangent map}.
\end{proposition}
\begin{proof}
This proof must remain separate.
\end{proof}
\end{statementproof}
\begin{remark}
This remark must remain separate.
\end{remark}
'''
        blocks = []
        for kind, title, label, number, declaration in [
            ('definition', 'Model', 'def:model', '1.1', 'model'),
            ('proposition', 'Model correspondence', 'prop:model', '1.2', 'correspondence'),
        ]:
            start = self.source.index('\\begin{' + kind + '}')
            blocks.append({
                'source': 'paper/content.tex', 'line': self.source[:start].count('\n') + 1,
                'title': title, 'type': kind.title(), 'labels': [label], 'id': number,
                'section': '1', 'page': 1,
                'declarations': [{'name': 'AOCM.' + declaration,
                                  'kind': 'definition' if kind == 'definition' else 'theorem'}],
            })
        files = {
            'paper/content.tex': self.source,
            'paper/sections/technical-support.tex': '',
            'paper/sections/preamble.tex': '',
            'paper/sections/references.bib':
                '@book{geometry, author={Author, A.}, title={Geometry}, year={2026}}',
            'formalization/status.json': json.dumps({
                'edition': 'aocm.pdf',
                'notationIndex': {'page': 7, 'destination': 'section*.139'},
                'blocks': blocks, 'sections': [{'key': '1', 'title': 'Mechanical data'}],
            }),
            'formalization/paper-map.json': '{}',
        }
        for name, content in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)

    def generate(self):
        with patch.object(blueprint, 'ROOT', self.root):
            return blueprint.generate()

    def test_unnumbered_notation_retains_its_body_and_reference_target(self):
        path = self.root / 'paper/content.tex'
        path.write_text(path.read_text() + r"""
\begin{notation}[Realization]
\phantomsection\label{notation:realization}
Use \(E\realizes P\) for the prescribed correspondence.
\end{notation}
\begin{remark}
See \hyperref[notation:realization]{the realization notation}.
\end{remark}
""")
        outputs, manifest = self.generate()
        chapter = outputs['AOCMVerso/Chapters/Chapter1.lean']
        self.assertIn(':::aocm_block "Notation" "" "Realization" "notation-realization"', chapter)
        self.assertIn('Use $`E\\mathrel{⤇} P` for the prescribed correspondence.', chapter)
        self.assertIn('[the realization notation](/chapter-1/#notation-realization)', chapter)
        self.assertEqual(manifest['notations'], 1)
        self.assertEqual(manifest['blocks'], 2)

    def test_reader_has_no_standalone_conventions_page_or_input(self):
        outputs, manifest = self.generate()
        self.assertNotIn('AOCMVerso/Conventions.lean', outputs)
        self.assertNotIn('AOCMVerso/Prerequisites.lean', outputs)
        self.assertNotIn('AOCMVerso.Conventions', outputs['AOCMVerso/Blueprint.lean'])
        self.assertNotIn('paper/sections/notation.tex', manifest['sourceHashes'])
        self.assertFalse((self.root / 'paper/sections/notation.tex').exists())
        self.assertFalse(any('/conventions/' in text for text in outputs.values()))

    def test_background_is_retained_without_absorbing_formal_blocks(self):
        outputs, manifest = self.generate()
        text = outputs['AOCMVerso/Chapters/Chapter1.lean']
        self.assertIn('*Geometric conventions.*', text)
        self.assertIn('Keep this explanation, including $' + chr(96) + r'\nabla^g' + chr(96), text)
        self.assertIn('*Differentiation.*', text)
        self.assertIn('Keep this separate explanation after the definition.', text)
        self.assertLess(text.index('*Geometric conventions.*'), text.index('This is the named definition.'))
        self.assertLess(text.index('This is the named definition.'), text.index('*Differentiation.*'))
        self.assertIn(':::aocm_proof\nThis proof must remain separate.\n:::', text)
        self.assertEqual(manifest['blocks'], 2)
        self.assertEqual(manifest['proofs'], 1)
        self.assertEqual(manifest['remarks'], 1)
        self.assertEqual(manifest['declarations'], 2)
        self.assertIn('geometry', manifest['citations'])
        self.assertNotIn('Needspace', text)

    def test_nested_headings_preserve_levels_and_surrounding_block_order(self):
        source = self.source.replace(
            r'\subsection{Models}',
            '\\subsection{Rod forests}\n\\subsubsection{Constraint geometry}',
        ).replace(
            r'\Needspace{12\baselineskip}',
            '\\subsubsection{Mechanical data and evolution}\n'
            r'\Needspace{12\baselineskip}',
        ).replace(
            r'\begin{statementproof}',
            '\\subsubsection{Motion, reactions, and energy}\n'
            r'\begin{statementproof}',
        ).replace(
            r'\begin{remark}',
            '\\subsubsection{Forced correspondences}\n' + r'\begin{remark}',
        ) + r'''
\subsection{Cart--pendulum}
\subsubsection{Model}
\begin{remark}
The cart model follows the forest construction.
\end{remark}
\subsubsection{Results}
\begin{remark}
The cart results follow its model.
\end{remark}
'''
        (self.root / 'paper/content.tex').write_text(source)
        status_path = self.root / 'formalization/status.json'
        status = json.loads(status_path.read_text())
        for block in status['blocks']:
            marker = '\\begin{' + block['type'].lower() + '}[' + block['title'] + ']'
            block['line'] = source[:source.index(marker)].count('\n') + 1
        status_path.write_text(json.dumps(status))

        outputs, manifest = self.generate()
        chapter = outputs['AOCMVerso/Chapters/Chapter1.lean']
        headings = [line for line in chapter.splitlines() if line.startswith(('# ', '## '))]
        self.assertEqual(headings, [
            '# Rod forests',
            '## Constraint geometry',
            '## Mechanical data and evolution',
            '## Motion, reactions, and energy',
            '## Forced correspondences',
            '# Cart–pendulum',
            '## Model',
            '## Results',
        ])
        ordered_content = [
            '# Rod forests\n', '## Constraint geometry\n', '*Geometric conventions.*',
            '## Mechanical data and evolution\n', 'This is the named definition.',
            '*Differentiation.*', 'Keep this separate explanation after the definition.',
            '## Motion, reactions, and energy\n', '"Proposition" "1.2"',
            'This proof must remain separate.', '## Forced correspondences\n',
            'This remark must remain separate.', '# Cart–pendulum\n', '## Model\n',
            'The cart model follows the forest construction.', '## Results\n',
            'The cart results follow its model.',
        ]
        positions = [chapter.index(content) for content in ordered_content]
        self.assertEqual(positions, sorted(positions))
        for heading in ['Mechanical data and evolution', 'Motion, reactions, and energy']:
            self.assertIn('\n:::\n\n## ' + heading + '\n', chapter)
        self.assertNotIn(r'\subsubsection', chapter)
        self.assertEqual(manifest['blocks'], 2)
        self.assertEqual(manifest['proofs'], 1)
        self.assertEqual(manifest['remarks'], 3)
        self.assertEqual(manifest['declarations'], 2)

    def test_local_background_aliases_reach_their_actual_wrappers(self):
        outputs, _ = self.generate()
        chapter = outputs['AOCMVerso/Chapters/Chapter1.lean']
        self.assertIn('[the metric convention](/chapter-1/#sec-connection-operations)', chapter)
        self.assertIn(':::aocm_block "" "" "" "sec-connection-operations"', chapter)
        self.assertIn('[the tangent map](/chapter-1/#prereq-tangent-map)', chapter)
        self.assertIn(':::aocm_block "" "" "" "prereq-tangent-map"', chapter)
        self.assertIn('*Differentiation.*', chapter)
        self.assertIn('The pointwise map is $`T_xf:T_xM\\to T_{f(x)}N`.', chapter)
        with patch.object(blueprint, 'ROOT', self.root):
            converter = Converter([], [])
        self.assertEqual(converter.reference('prereq:tangent-alias'),
                         '[prereq:tangent-alias](/chapter-1/#prereq-tangent-map)')

    def test_paper_links_use_complete_manuscript_and_resolved_pages(self):
        outputs, _ = self.generate()
        chapter = outputs['AOCMVerso/Chapters/Chapter1.lean']
        self.assertIn('[Paper, p. 1](/../output/pdf/aocm.pdf#page=1)', chapter)
        self.assertNotIn('content-preview.pdf', chapter)
        self.assertNotIn('introduction-preview.pdf', chapter)
        with patch.object(blueprint, 'ROOT', self.root):
            converter = Converter([], [], {'page': 7, 'destination': 'section*.139'})
        self.assertEqual(converter.reference('sec:notation'),
                         '[symbol index](/../output/pdf/aocm.pdf#page=7)')
        status_path = self.root / 'formalization/status.json'
        status = json.loads(status_path.read_text())
        status['edition'] = 'content-preview.pdf'
        status_path.write_text(json.dumps(status))
        with self.assertRaisesRegex(AssertionError, 'complete manuscript'):
            self.generate()

    def test_generation_prunes_obsolete_generated_modules_and_preserves_other_sources(self):
        package = self.root / 'formalization/verso'
        obsolete = [package / name for name in [
            'AOCMVerso/Prerequisites.lean',
            'AOCMVerso/Conventions.lean',
            'AOCMVerso/Chapters/Chapter13.lean',
            'AOCMVerso/Declarations/Formal13.lean',
        ]]
        retained = [package / name for name in [
            'AOCMVerso/Support.lean',
            'AOCMVerso/Chapters/Notes.lean',
            'AOCMVerso/Chapters/Chapter99.lean',
            'AOCMVerso/Declarations/Notes.lean',
        ]]
        for path in obsolete + retained:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(blueprint.HEADER + 'obsolete' if path in obsolete else 'retained')
        with patch.object(blueprint, 'ROOT', self.root), patch.object(blueprint, 'PACKAGE', package):
            with patch('sys.argv', ['generate_verso_blueprint.py']), contextlib.redirect_stdout(io.StringIO()):
                blueprint.main()
            for path in obsolete:
                self.assertFalse(path.exists())
            for path in retained:
                self.assertEqual(path.read_text(), 'retained')
            self.assertFalse((package / 'AOCMVerso/Conventions.lean').exists())
            self.assertTrue((package / 'AOCMVerso/Chapters/Chapter1.lean').exists())
            self.assertTrue((package / 'AOCMVerso/Declarations/Formal1.lean').exists())
            for path in obsolete:
                with self.subTest(obsolete=path.name):
                    path.write_text(blueprint.HEADER + 'stale')
                    with patch('sys.argv', ['generate_verso_blueprint.py', '--check']):
                        with self.assertRaisesRegex(AssertionError, 'Remove obsolete Verso source'):
                            blueprint.main()
                    self.assertTrue(path.exists(), 'Check mode must not remove files')
                    path.unlink()


if __name__ == "__main__":
    unittest.main()
