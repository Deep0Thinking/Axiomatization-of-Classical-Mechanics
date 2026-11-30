# Build and verify

Run the commands below from the repository root unless indicated otherwise.

## Paper

Use Python 3.11+ and a TeX distribution providing pdfLaTeX, BibTeX and latexmk.

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 scripts/build_paper.py
python3 scripts/paper_validation.py
python3 scripts/check_repository.py
```

The build produces the complete manuscript, checks TeX and BibTeX diagnostics and
records active source/PDF hashes in `paper/validation.json`. Review rendered
pages after changes; matching hashes do not certify mathematical correctness.

## Lean and correspondence

Install Lean through elan and use Python 3.11+ for the verification tools.
Lean, mathlib and documentation dependencies are pinned in their respective
packages.

```sh
cd formalization
lake exe cache get
cd ..
python3 scripts/test_lean_architecture.py
python3 scripts/check_formalization.py --check --timeout 3600
```

This compiles `AOCM`, `AOCMTest` and `AOCMChecks`, checks admissions and
dependencies against the protected baseline, and compares the results with
the saved audit reports without replacing them. Temporary results are written
to `tmp/formalization-check/`.

After Lean changes, regenerate and review the audit reports:

```sh
python3 scripts/check_formalization.py --timeout 3600
```

### Comparator

The toolchain's Comparator replays exported declarations in a fresh Lean kernel and checks their axiom
dependencies. It uses trusted local sources without process isolation. Challenge
and solution import the same AOCM snapshot, so their comparison is not an
independent specification check. No additional kernel is used.

To reproduce the run with the pinned Lean toolchain:

```sh
python3 scripts/check_comparator.py --trusted-local --batch-size 1000
```

The checker verifies tool revisions and unchanged sources, records target and
export inventories in `formalization/validation/comparator.json`, and writes
logs under ignored `tmp/`. The exporter and kernel checker come from the pinned
compiler distribution. This workflow is for reviewed code, not untrusted submissions.

CI and website builds check that the saved result still matches the sources:

```sh
python3 scripts/check_comparator.py --check-record
```

That command does not rerun Comparator. Changes to the library or checker
require a fresh run before updating the recorded verification claim.

### Palomar preparation

The [Challenge](../formalization/Palomar/Challenge.lean) and
[Solution](../formalization/Palomar/Solution.lean) concern a Euclidean,
positive-scalar-mass specialization of the three-way correspondence. The
[metadata](../formalization/formalization.yaml) records its scope and review
status. This package has not been registered with Palomar.

Palomar requires every submitted Lean source to use the module system. The
main project's documentation generators still depend on legacy modules.
Prepare a source-only snapshot for an immutable tag in the **same repository**;
keep the complete project and its documentation on `main`.

After the mathematical sources and dependencies are frozen:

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

The first command lists the allowlist without copying. The second requires an
absent or empty destination and copies no previous verification reports. Run
the independent checks against the staged sources:

```sh
git clone https://github.com/PalomarRegistry/PalomarSubmission.git tmp/PalomarSubmission
git -C tmp/PalomarSubmission checkout --detach 351a8fde2398f75215fc3e4ada37061d0ef4f151
python3 scripts/test_palomar_validation.py
python3 scripts/check_palomar.py --source-root tmp/palomar-snapshot --policy-dir tmp/PalomarSubmission
python3 scripts/check_palomar.py --source-root tmp/palomar-snapshot --policy-dir tmp/PalomarSubmission --run
```

On a machine without Linux's bubblewrap, add `--trusted-local` to the last
command only for reviewed local sources. The comparison requires Lean and
NanoDa acceptance. Logs remain in the snapshot's ignored `tmp/palomar-check/`;
a successful run records its scope and source hashes in
`formalization/validation/palomar.json`. `--check-record --source-root PATH`
checks only that record's freshness.

For the additional con-ron replay, add `--trusted-local --con-ron` to the
`--run` command. This exports the two independent modules explicitly, passes
those exports to Comparator, and then checks the identical Solution export
with `con-ron --jobs=2 --verified`. A recognized support or capacity decline is
recorded separately from acceptance; rejection or an unrecognized error fails
the check. This optional workflow runs only reviewed local sources.

Local checks do not reproduce Palomar's isolated dependency audit, additional
checker replay or editorial review. Snapshot preparation creates no Git refs
and publishes nothing. Review the final source tree before creating its tagged
commit; keep the repository private until publication is authorized. A future
submission must identify that full immutable commit, project `formalization`,
metadata `formalization/formalization.yaml`, and configuration
`formalization/Palomar/comparator.json`.

Before selecting that commit, compare its complete tree with the reviewed
snapshot. This check permits only the source allowlist and five fresh JSON
verification reports, and rejects extra files, symbolic links and changed bytes:

```sh
python3 scripts/prepare_palomar_snapshot.py --verify-snapshot tmp/palomar-snapshot --commit FULL_COMMIT_ID
```

This command reads the existing commit without creating or changing Git refs.

### Manuscript correspondence

To refresh the paper-to-Lean correspondence and Blueprint sources, first build
the paper as above, then run:

```sh
python3 scripts/build_formalization_status.py
python3 scripts/generate_verso_blueprint.py
```

After manuscript changes, review the evidence in
[the topic inventory](../coverage/topics.json), then refresh its manuscript
locations and source hashes:

```sh
python3 scripts/build_coverage.py
python3 scripts/build_coverage.py --check
python3 scripts/build_reference_inventory.py
python3 scripts/build_reference_inventory.py --check
```

The reference inventory retains reviewed descriptions and topic areas while
refreshing bibliographic details and manuscript links. Review these descriptions
when a citation's use changes; add or remove records when the bibliography changes.

## Documentation and website

Use Node 24 and Ruby 4.0 with Bundler, together with the pinned Lean toolchain.
The preview server also requires Python 3. The isolated
[doc-gen4 package](../formalization/docbuild/README.md) and
[Verso package](../formalization/verso/README.md) each require their matching
mathlib cache. From the repository root:

```sh
npm ci --prefix website
cd website
bundle config set --local path vendor/bundle
bundle install
cd ../formalization/docbuild
lake exe cache get
cd ../verso
lake exe cache get
cd ../..
npm run export:api --prefix website
npm run export:blueprint --prefix website
npm run build --prefix website
python3 scripts/check_public_release.py
npm run preview --prefix website
```

Open <http://127.0.0.1:4321/Axiomatization-of-Classical-Mechanics/>.
Commit reviewed source changes before either documentation export: source links
must identify a commit containing those files. Archives and manifests are
generated in ignored `website/reference/`; do not commit them. Every website
build checks their source hashes and output checksums. Regenerate them after
relevant source changes. Page-only changes require only the website build.

The generated site is `website/dist/`. CI generates the native documentation,
builds and checks the site, and deploys the checked artifact from `main` in the
canonical repository to GitHub Pages. Pull requests build without deploying.
To check source files and Git history before generating documentation, run
`python3 scripts/check_public_release.py --source-only`; this does not check the
website artifacts.

## Repository layout

| Directory | Contents |
| --- | --- |
| [paper/](../paper/) | Manuscript sources and bibliography. |
| [formalization/](../formalization/) | Lean library, tests, audit reports and documentation packages. |
| [coverage/](../coverage/) | Mechanics topics and links to manuscript and Lean results. |
| [website/](../website/) | Website sources and native documentation exporters. |
| [scripts/](../scripts/) | Build and verification tools. |
| [output/pdf/](../output/pdf/) | Complete manuscript PDF. |
| [docs/](./) | Build and mathematical writing guides. |
