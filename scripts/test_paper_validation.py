"""Regression tests for manuscript source and artifact freshness."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_paper_logs import log_diagnostics
from paper_validation import (
    BUILD_INPUTS, EDITIONS, check_manifest, current_manifest, write_manifest,
)


class PaperLogTests(unittest.TestCase):
    def check_log(self, text, *, auxiliary="\\relax\n", bibliography_log=None):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "tmp/pdfs").mkdir(parents=True)
            for edition in EDITIONS:
                (root / "tmp/pdfs" / f"{edition}.log").write_text(text)
                if auxiliary is not None:
                    (root / "tmp/pdfs" / f"{edition}.aux").write_text(auxiliary)
                if bibliography_log is not None:
                    (root / "tmp/pdfs" / f"{edition}.blg").write_text(bibliography_log)
            return log_diagnostics(root)

    def test_ignored_engine_error_is_rejected(self):
        line = "ignored error: Infinite glue shrinkage found in box being split [90] [91])"
        self.assertEqual(self.check_log("ordinary progress\n" + line),
                         [f"tmp/pdfs/{edition}.log:2: {line}" for edition in EDITIONS])

    def test_other_tex_diagnostics_are_rejected(self):
        for line in ("LaTeX Warning: Reference undefined.",
                     "Overfull \\hbox (1pt too wide)",
                     "Underfull \\vbox (badness 10000)",
                     "! Undefined control sequence."):
            with self.subTest(line=line):
                self.assertTrue(self.check_log(line))

    def test_ordinary_progress_is_accepted(self):
        self.assertEqual(self.check_log(
            "Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)\n"
            "(./sections/notation-index.tex [89] [90])\n"
            "Output written on aocm.pdf (97 pages).\n"), [])

    def test_bibtex_author_editor_warning_is_rejected(self):
        line = "Warning--can't use both author and editor fields in lagrange1997"
        self.assertEqual(self.check_log(
            "", auxiliary=r"\bibdata{references}",
            bibliography_log="This is BibTeX\n" + line),
            [f"tmp/pdfs/{edition}.blg:2: {line}" for edition in EDITIONS])

    def test_bibtex_errors_and_summaries_are_rejected(self):
        for line in ("Repeated entry---line 12 of file references.bib",
                     "I couldn't open database file references.bib",
                     "I found no \\bibstyle command---while reading file aocm.aux",
                     "I'm skipping whatever remains of this entry",
                     "ignored error: invalid bibliography entry",
                     "(There was 1 error message)",
                     "(There were 2 error messages)",
                     "(There was 1 warning)"):
            with self.subTest(line=line):
                self.assertEqual(self.check_log(
                    "", auxiliary=r"\bibdata{references}", bibliography_log=line),
                    [f"tmp/pdfs/{edition}.blg:1: {line}" for edition in EDITIONS])

    def test_clean_bibtex_log_and_function_statistics_are_accepted(self):
        self.assertEqual(self.check_log(
            "", auxiliary="\\bibstyle{plainurl}\n\\bibdata{references}\n",
            bibliography_log=(
                "This is BibTeX, Version 0.99d\n"
                "Database file #1: sections/error.bib\n"
                "You've used 73 entries,\n"
                "and the built_in function-call counts, 32386 in all, are:\n"
                "warning$ -- 0\nwrite$ -- 500\n")), [])

    def test_bibliography_requires_bibtex_log(self):
        self.assertEqual(self.check_log("", auxiliary=r"\bibdata{references}"),
                         [f"tmp/pdfs/{edition}.blg: missing BibTeX log required by "
                          f"tmp/pdfs/{edition}.aux" for edition in EDITIONS])

    def test_no_bibliography_needs_no_bibtex_log(self):
        self.assertEqual(self.check_log("", auxiliary=r"\bibstyle{plainurl}"), [])

    def test_no_bibliography_ignores_stale_bibtex_log(self):
        self.assertEqual(self.check_log(
            "", bibliography_log="Warning--obsolete bibliography entry"), [])

    def test_missing_auxiliary_is_reported(self):
        self.assertEqual(self.check_log("", auxiliary=None),
                         [f"tmp/pdfs/{edition}.aux: missing auxiliary file; "
                          "rebuild the edition before checking bibliography logs"
                          for edition in EDITIONS])


class BlockReferenceTests(unittest.TestCase):
    def check_source(self, source):
        from check_repository import check_block_references
        return check_block_references({Path('content.tex'): source})

    def test_migrated_label_uses_current_environment(self):
        source = r'\begin{theorem}\label{prop:initial}\end{theorem}'
        self.assertEqual(self.check_source(source + r'Theorem~\ref{prop:initial}'), 1)
        with self.assertRaisesRegex(AssertionError, 'Wrong reference type'):
            self.check_source(source + r'Proposition~\ref{prop:initial}')

    def test_unnumbered_blocks_require_named_links(self):
        for kind in ('example', 'remark', 'notation'):
            source = rf'\begin{{{kind}}}\label{{local}}\end{{{kind}}}'
            with self.subTest(kind=kind):
                for command in ('ref', 'autoref', 'cref', 'Cref', 'eqref'):
                    with self.assertRaisesRegex(AssertionError, 'unnumbered block'):
                        self.check_source(source + rf'\{command}{{local}}')
                self.assertEqual(self.check_source(source + r'\hyperref[local]{named block}'), 0)

    def test_block_reference_cannot_target_a_section(self):
        with self.assertRaisesRegex(AssertionError, 'no block target'):
            self.check_source(r'\section{Context}\label{context} Theorem~\ref{context}')

    def test_comments_do_not_create_false_references(self):
        source = r'\begin{theorem}\label{new}\end{theorem}'
        source += '\n% ' + r'Proposition~\ref{new}'
        self.assertEqual(self.check_source(source), 0)

    def test_grouped_references_check_every_target(self):
        source = r'\begin{remark}\label{note}\end{remark}'
        with self.assertRaisesRegex(AssertionError, 'unnumbered block'):
            self.check_source(source + r'\cref{some-theorem, note}')


class PaperManifestTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        for name in BUILD_INPUTS:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("build input\n")
        (self.root / "paper/sections").mkdir(parents=True)
        (self.root / "output/pdf").mkdir(parents=True)
        for edition in EDITIONS:
            (self.root / "paper" / f"{edition}.tex").write_text(r"\input{sections/main}")
            (self.root / "output/pdf" / f"{edition}.pdf").write_bytes(b"recorded artifact")
        (self.root / "paper/sections/main.tex").write_text(
            "\\input{content}\n\\bibliography{sections/references}\n")
        (self.root / "paper/content.tex").write_text("body\n")
        (self.root / "paper/sections/references.bib").write_text("bibliography\n")
        write_manifest(self.root)

    def test_active_inputs_and_artifacts_match(self):
        check_manifest(self.root)
        manifest = current_manifest(self.root)
        self.assertIn("paper/content.tex", manifest["inputs"])
        self.assertIn("paper/sections/references.bib", manifest["inputs"])
        self.assertEqual(set(manifest["artifacts"]), {
            "output/pdf/aocm.pdf",
        })
        self.assertFalse(any("companion" in p for p in manifest["inputs"]))

    def test_changed_source_is_stale(self):
        (self.root / "paper/content.tex").write_text("changed theorem\n")
        with self.assertRaisesRegex(ValueError, "rebuild"):
            check_manifest(self.root)

    def test_changed_build_script_is_stale(self):
        (self.root / "scripts/build_paper.py").write_text("changed builder\n")
        with self.assertRaisesRegex(ValueError, "rebuild"):
            check_manifest(self.root)

    def test_changed_pdf_is_stale(self):
        (self.root / "output/pdf/aocm.pdf").write_bytes(b"different artifact")
        with self.assertRaisesRegex(ValueError, "rebuild"):
            check_manifest(self.root)

    def test_new_active_input_is_not_omitted(self):
        (self.root / "paper/content.tex").write_text(r"\input{sections/addition}")
        (self.root / "paper/sections/addition.tex").write_text("additional result\n")
        self.assertIn("paper/sections/addition.tex", current_manifest(self.root)["inputs"])
        with self.assertRaisesRegex(ValueError, "rebuild"):
            check_manifest(self.root)

    def test_missing_edition_source_fails(self):
        (self.root / "paper/aocm.tex").unlink()
        with self.assertRaises(FileNotFoundError):
            current_manifest(self.root)

    def test_missing_pdf_fails(self):
        (self.root / "output/pdf/aocm.pdf").unlink()
        with self.assertRaises(FileNotFoundError):
            current_manifest(self.root)

    def test_missing_build_input_fails(self):
        (self.root / "scripts/build_paper.py").unlink()
        with self.assertRaises(FileNotFoundError):
            current_manifest(self.root)


if __name__ == "__main__":
    unittest.main()
