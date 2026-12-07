# Repository maintenance

Review the mathematical changes and verification results before merging. Use
merge commits and delete merged topic branches. Publication assembly builds the
paper and website from the resulting commit on `main`.

## Contribution review

Apply the [contribution policy](../CONTRIBUTING.md) to contributor and maintainer
work alike. Triage scope and review capacity before detailed review. Ask concrete
questions about unclear claims, assumptions or design choices; credentials,
writing style and AI detectors are not evidence of understanding. When deferring
work, give a specific reason and a useful next step. Repeated disregard after
clear guidance and a warning may justify contribution restrictions.

Review changes to public definitions, hypotheses, conclusions, independent
contracts and verification policy explicitly. Check paper mappings against actual
declaration types and specialization proofs, including domains, quantifiers and
regularity. Coordinate manuscript corrections with the author and update affected
mapping or coverage inputs before merging. Generated reports cannot establish
these authored claims' mathematical correctness.

For substantial mathematical changes, record the actual human reviewer, reviewed
revision and scope in the PR. Review covers changed statements, essential
assumptions and intended interpretation; update it when later edits change that
mathematics. Defer a change if the necessary expertise is unavailable. Enable
automatic merge only after applicable review is complete.

## Labels

Maintainers manage labels; contributors need not select them. Retain the existing
categories and use workflow labels only while their condition holds.

| Purpose | Labels |
| --- | --- |
| Kind | `bug`, `enhancement`, `question` |
| Area | `lean`, `paper`, `documentation`, `website`, `infrastructure`, `accessibility` |
| Scope or design decision pending | `needs discussion` |
| Specific reviewer request awaiting a response | `awaiting author` |
| Already addressed elsewhere | `duplicate` |
| Contribution opportunities | `good first issue`, `help wanted` |

`bug` includes suspected errors. Use `good first issue` for agreed, bounded tasks
with starting files, an expected result and a verification method; `help wanted`
means work is open to contributors. Remove workflow labels when resolved.
AI provenance belongs in the contribution text. GitHub already records drafts,
reviews and check results; labels do not certify correctness or merge readiness.
Questions can use Issues. Discussions, the wiki and project boards remain disabled.

## Branch protection

[branch-protection.json](branch-protection.json) specifies the policy for `main`:
pull requests, current successful `structure`, `lean`, `paper`, and `website`
checks, resolved conversations, and no force pushes or branch deletion. The
policy includes administrators. Committing this file does not activate it.

The independent approval count is zero while the project has one maintainer:
an author cannot approve their own PR. Contributor PRs still receive maintainer
review. Set the count to one when a second maintainer can review the owner's work.
This setting does not enforce the human mathematical review requirement;
maintainers must record that review in the PR.

```sh
gh api --method PUT repos/Deep0Thinking/Axiomatization-of-Classical-Mechanics/branches/main/protection \
  --input .github/branch-protection.json
```

Keep required workflows free of event-level path filters so every PR reports
all required checks. Conditional jobs must report what they actually checked;
a source-only gate must not claim that a publication build ran.

## Actions and publication

Keep workflow tokens read-only and permission to approve pull requests disabled.
Run fork contributions on GitHub-hosted runners, without deployment credentials
or access to self-hosted machines. Do not use `pull_request_target` to execute
contributor code. Require approval before workflows from external contributors:

```sh
gh api --method PUT repos/Deep0Thinking/Axiomatization-of-Classical-Mechanics/actions/permissions/fork-pr-contributor-approval \
  -f approval_policy=all_external_contributors
```

Review changes to build scripts before approving their execution. Keep
Dependabot alerts enabled and review dependency updates normally. Private fork
workflows remain disabled.

Only deployment jobs receive Pages and OIDC write permissions. They publish the
checked `website/dist/` artifact from canonical `main`. Pull requests and forks
cannot deploy. Serialize deployments with the `github-pages` environment and
restrict that environment to `main`; configure Pages to use GitHub Actions.

The publication workflow generates its PDF, verification records, coverage,
Blueprint and API documentation from committed source inputs. Preserve the
source revision and output hashes with the artifact. An unsuccessful build
must leave the previous published version in place. For durable releases,
attach the checked paper and verification artifacts to the corresponding tag.
Never represent an old replay record as verification of changed sources.

See [local publication](#local-publication) for assembly commands. Generated
files remain ignored and do not require follow-up commits.

## Local publication

Run commands from the repository root unless indicated otherwise. Lean setup is
in [Contributing](../CONTRIBUTING.md#build-and-check). Paper builds need Python
3.11+ and a TeX distribution with pdfLaTeX, BibTeX and latexmk:

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 scripts/build_paper.py
```

The author maintains the manuscript sources. Inspect changed pages in
`output/pdf/aocm.pdf`; the build records source and output hashes in
`paper/validation.json`. Successful compilation and matching hashes do not
establish mathematical correctness.

For full publication, also install Node 24, Ruby 4.0 and Bundler:

```sh
npm ci --prefix website
cd website
bundle config set --local path vendor/bundle
BUNDLE_FROZEN=true bundle install
cd ..
python3 scripts/build_publication.py --trusted-local
npm run preview --prefix website
```

Commit reviewed source changes before assembly: API and Blueprint source links
identify the exact source commit. Assembly performs the Lean audit and fresh
Comparator replay, builds the paper, resolves its correspondence and coverage,
generates native documentation, and validates `website/dist/`. Documentation
packages reuse identically pinned library dependencies and build their additional
dependencies separately. Preview at
<http://127.0.0.1:4321/Axiomatization-of-Classical-Mechanics/>.

The command runs sources without process isolation; `--trusted-local` is for
reviewed local sources. Publication CI uses fresh replay. For an already-replayed
local snapshot, `--reuse-replay` verifies the existing record and rejects changed
sources or a stale record.

### Verification operations

A fresh local Lean audit needs no previous reports:

```sh
python3 scripts/check_formalization.py --timeout 3600
```

It builds the library, interface tests and axiom audit, then records source hashes,
axiom dependencies and architecture under `formalization/validation/`. In PRs,
CI supplies `--baseline-ref BASE_COMMIT` using the exact trusted base commit.
Public declarations protected by either baseline must remain present; recognized
private and compiler-generated auxiliaries may change. Presence checks do not
establish unchanged statement types or hypotheses. Optional `--check` rebuilds
and compares an existing local report.

Comparator exports the library, checks axiom dependencies and replays declarations
in a fresh Lean kernel. Same-module replay does not independently compare the
formalization with the manuscript or preserve statements across revisions.

```sh
python3 scripts/check_comparator.py --trusted-local --batch-size 1000
python3 scripts/check_comparator.py --check-record
python3 scripts/check_public_release.py --source-only
```

`--check-record` checks freshness without replay. `--source-only` checks the public
source boundary without generated documentation; full publication validation also
checks the resulting artifact and its provenance.

## Palomar preparation

[Challenge](../formalization/Palomar/Challenge.lean) independently states a
Euclidean positive-scalar-mass specialization of the three-way correspondence;
[Solution](../formalization/Palomar/Solution.lean) connects it to the library.
These are separate from the default build targets. Deliberate statement holes
occur only in the Challenge. The [metadata](../formalization/formalization.yaml)
records scope and review status. The existing
[submission snapshot](https://github.com/Deep0Thinking/Axiomatization-of-Classical-Mechanics/tree/palomar-correspondence-v0.1)
and its [official preflight](https://github.com/Deep0Thinking/Axiomatization-of-Classical-Mechanics/actions/runs/46546248372)
identify the submitted sources; ordinary contributions do not modify that snapshot.

For a future submission, freeze the mathematical sources and dependencies, then
prepare a Lean-only snapshot. Palomar requires Lean's module system; the project's
documentation dependencies still include legacy modules.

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

The first command lists the allowlist; the second copies into an absent or empty
destination without reusing old verification reports. Check the snapshot against
the pinned submission policy:

```sh
git clone https://github.com/PalomarRegistry/PalomarSubmission.git tmp/PalomarSubmission
git -C tmp/PalomarSubmission checkout --detach 351a8fde2398f75215fc3e4ada37061d0ef4f151
python3 scripts/check_palomar.py --source-root tmp/palomar-snapshot --policy-dir tmp/PalomarSubmission
python3 scripts/check_palomar.py --source-root tmp/palomar-snapshot --policy-dir tmp/PalomarSubmission --run
```

On a machine without Linux's bubblewrap, add `--trusted-local` only for reviewed
local sources. Optional `--con-ron` replay also requires `--trusted-local`; its
report distinguishes acceptance, rejection and recognized support or capacity
declines. These checks do not replace Palomar's isolated dependency audit or
editorial review.

Before creating a submission tag, compare its selected commit with the reviewed
snapshot:

```sh
python3 scripts/prepare_palomar_snapshot.py --verify-snapshot tmp/palomar-snapshot --commit FULL_COMMIT_ID
```

This reads the existing commit without changing Git refs. Identify the immutable
commit, project `formalization`, metadata `formalization/formalization.yaml` and
configuration `formalization/Palomar/comparator.json` in a submission.

## Repository setup

Pushing files does not copy GitHub settings. For a replacement repository,
configure the merge policy, labels, branch protection and Actions permissions,
then put the issue forms, PR template and contribution guide on `main`. Before
opening contributions, verify the required CI checks. Resolve infrastructure
failures without bypassing proof or deployment checks.
