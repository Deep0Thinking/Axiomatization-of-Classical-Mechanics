# Build and verify

Run commands from the repository root unless indicated otherwise.

## Lean contributions

Install Lean through elan. The toolchain and dependencies are pinned. For a
Lean-only change, the local workflow is:

```sh
cd formalization
lake exe cache get
lake build AOCM.Subject.Module
# Build affected interface tests, or all default targets:
lake build
```

Replace `AOCM.Subject.Module` with the module being changed. This workflow does
not require TeX, Node or Ruby. Submit source changes, relevant imports, docstrings
and tests. Do not commit generated PDFs, audit reports, source locations or
Blueprint chapters. See [Contributing](../CONTRIBUTING.md).

CI builds the library and independent contracts and performs a fresh admission,
axiom and architecture audit. To run that audit locally with Python 3.11+:

```sh
python3 scripts/check_formalization.py --timeout 3600
```

No previous reports are needed. The command writes ignored reports under
`formalization/validation/`. In pull requests, CI also supplies
`--baseline-ref BASE_COMMIT`, where `BASE_COMMIT` is the full commit identifier
of the trusted PR base. Public declarations protected by either baseline must
remain present. Recognized private and compiler-generated auxiliaries may
change. This checks names, not equality of theorem types or hypotheses;
independent statement contracts and mathematical review remain necessary.

The optional `--check` mode rebuilds and compares an existing local report.
It is useful for reproducing a verification record, not required for submitting
a contribution.

## Manuscript contributions

Edit the LaTeX sources and bibliography. For a local PDF preview, use Python
3.11+ and a TeX distribution providing pdfLaTeX, BibTeX and latexmk:

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 scripts/build_paper.py
```

The complete manuscript is generated at `output/pdf/aocm.pdf`. The build checks
TeX and BibTeX diagnostics and records its source and output hashes in the
ignored `paper/validation.json`. Inspect changed pages after editing the paper.
Neither a successful build nor matching hashes establishes mathematical
correctness.

`formalization/paper-map.json` records the reviewed correspondence between paper
blocks and Lean declarations. Topic and reference descriptions live in
`coverage/`. Update these authored inputs when their meaning changes; generated
pages, source locations and hashes are handled by the publication build. A
supporting Lean lemma does not need its own manuscript block.

## Publication and website

This workflow is for maintainers and contributors working on publication
integration. It runs after reviewed changes reach `main`, and for PR previews
that affect the manuscript, mappings, website or publication tools. Ordinary
Lean-only PRs do not rebuild the complete publication.

In addition to the Lean and paper dependencies, use Node 24, Ruby 4.0 and Bundler:

```sh
npm ci --prefix website
cd website
bundle config set --local path vendor/bundle
BUNDLE_FROZEN=true bundle install
cd ..
python3 scripts/build_publication.py --trusted-local
```

Commit reviewed source changes before publication assembly. API and Blueprint
source links identify the exact source commit. The assembly performs a fresh
Lean audit and Comparator replay, builds the paper, resolves manuscript
correspondences and coverage, generates native doc-gen4 and Verso Blueprint
pages, and validates the complete site. Generated outputs are ignored build
artifacts, not contribution inputs.

The documentation packages reuse identically pinned dependencies from the Lean
library. Their builds compile any additional documentation dependencies.

For an already-replayed local snapshot, `--reuse-replay` checks the existing
record instead of repeating Comparator. A changed source or stale record is
rejected. Publication CI always uses the fresh-replay default.

To preview the resulting `website/dist/`:

```sh
npm run preview --prefix website
```

Open <http://127.0.0.1:4321/Axiomatization-of-Classical-Mechanics/>. The canonical
`main` workflow deploys only a successfully checked artifact. Pull requests
produce previews and verification artifacts without deploying. The paper PDF
is available on the project website; durable publication snapshots can be
attached to tagged releases.

### Verification scope

Comparator exports the reviewed AOCM snapshot, checks axiom dependencies and
replays declarations in a fresh Lean kernel. This same-module replay does not
independently compare the formalization with the manuscript or preserve theorem
statements across revisions. The permitted logical axioms remain `propext`,
`Classical.choice` and `Quot.sound`; the library admits no proof holes.

The publication command runs reviewed sources without process isolation. Do not
use it to execute an unreviewed submission on a trusted workstation. PR builds
run on GitHub-hosted runners with read-only permissions and no publishing
credentials.

Individual checks remain available:

```sh
python3 scripts/check_repository.py
python3 -m unittest discover -s scripts -p 'test_*.py'
python3 scripts/check_comparator.py --trusted-local --batch-size 1000
python3 scripts/check_comparator.py --check-record
python3 scripts/check_public_release.py --source-only
```

`--check-record` verifies that an existing Comparator record matches its sources;
it does not rerun the replay. `--source-only` checks the public source boundary
without requiring generated documentation. Full publication validation also
checks the generated artifact and its provenance.

## Palomar preparation

The [Challenge](../formalization/Palomar/Challenge.lean) and
[Solution](../formalization/Palomar/Solution.lean) concern a Euclidean,
positive-scalar-mass specialization of the three-way correspondence. The
[metadata](../formalization/formalization.yaml) records its scope and review
status. The immutable
[source snapshot](https://github.com/Deep0Thinking/Axiomatization-of-Classical-Mechanics/tree/palomar-correspondence-v0.1)
has been submitted; it is not yet registered. Ordinary contributions do not
modify an existing submission snapshot.

For a future submission, freeze the mathematical sources and dependencies,
then prepare a Lean-only snapshot in the same repository. Palomar requires
submitted sources to use Lean's module system; the project's documentation
dependencies still include legacy modules.

```sh
python3 scripts/prepare_palomar_snapshot.py
python3 scripts/prepare_palomar_snapshot.py --output tmp/palomar-snapshot
cd tmp/palomar-snapshot/formalization
lake exe cache get
lake build Palomar.Challenge Palomar.Solution
cd ../../..
python3 tmp/palomar-snapshot/scripts/check_formalization.py
python3 tmp/palomar-snapshot/scripts/check_comparator.py --trusted-local
```

The first command lists the source allowlist. The second copies into an absent
or empty destination without reusing old verification reports. To run the
independent checks against the pinned submission policy:

```sh
git clone https://github.com/PalomarRegistry/PalomarSubmission.git tmp/PalomarSubmission
git -C tmp/PalomarSubmission checkout --detach 351a8fde2398f75215fc3e4ada37061d0ef4f151
python3 scripts/check_palomar.py --source-root tmp/palomar-snapshot --policy-dir tmp/PalomarSubmission
python3 scripts/check_palomar.py --source-root tmp/palomar-snapshot --policy-dir tmp/PalomarSubmission --run
```

On a machine without Linux's bubblewrap, add `--trusted-local` only for reviewed
local sources. The optional `--con-ron` replay additionally requires
`--trusted-local`; its report distinguishes acceptance, rejection and a
recognized support or capacity decline. Local checks do not replace Palomar's
isolated dependency audit or editorial review.

Before creating a submission tag, compare the selected commit with the reviewed
snapshot:

```sh
python3 scripts/prepare_palomar_snapshot.py --verify-snapshot tmp/palomar-snapshot --commit FULL_COMMIT_ID
```

This reads the existing commit without changing Git refs. A submission must
identify that immutable commit, project `formalization`, metadata
`formalization/formalization.yaml`, and configuration
`formalization/Palomar/comparator.json`.

## Repository layout

| Directory | Authored inputs |
| --- | --- |
| [paper/](../paper/) | Manuscript sources and bibliography. |
| [formalization/](../formalization/) | Lean library, tests, verification policy and documentation packages. |
| [coverage/](../coverage/) | Reviewed topic descriptions, references and correspondence metadata. |
| [website/](../website/) | Website sources and native documentation exporters. |
| [scripts/](../scripts/) | Build and verification tools. |
| [docs/](./) | Build and mathematical writing guides. |
