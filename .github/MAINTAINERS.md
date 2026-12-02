# Repository maintenance

Review the mathematical changes and verification results before merging. Use
merge commits and delete merged topic branches. Publication assembly builds the
paper and website from the resulting commit on `main`.

## Contribution review

Accept focused source-only pull requests. Contributors are not responsible for
refreshing generated PDFs, audit reports, coverage locations or Blueprint
chapters. Missing generated files alone do not make a contribution a draft.
Complete incremental results can be merged while a larger programme remains
open. Discuss scope and design before asking for substantial additional work;
defer work that cannot yet receive adequate review.

Review changes to public definitions, hypotheses, conclusions, independent
contracts and verification policy explicitly. The paper map and topic
descriptions are authored claims: generated reports cannot establish their
mathematical correctness. Coordinate necessary manuscript, mapping and coverage
source corrections before merging changes to represented statements. Contributors
may flag these effects without knowing the publication tooling. Supporting
library results need not each appear in the manuscript.

Preserve statements during refactors. For a mathematical correction, review
the defect, changed hypotheses or conclusion, and downstream consequences;
adding a missing hypothesis may be necessary. Never alter independent contracts
merely to conceal a regression. Apply the
[contribution policy](../CONTRIBUTING.md) consistently.

When reviewing paper mappings, check actual declaration types and any required
specialization proofs, including quantifiers, domains and regularity. Prefer
independent interface checks and regression examples to tests that repeat proofs.

Fresh Lean CI builds the library and contracts and checks architecture, admissions
and axiom dependencies. The protected baseline is also read from the exact PR
base commit; changing the PR's baseline cannot conceal a removed protected
public declaration. Private and recognized compiler-generated auxiliaries are
excluded. Declaration-presence checks do not establish unchanged statement types.

All required check names report on every PR. Ordinary Lean-only changes use the
source checks without rebuilding the full publication. Changes to manuscript,
mappings, website or publication tooling receive a complete publication preview.
That build runs Comparator, generates fresh reports and documentation, and
validates the resulting artifact. A record-freshness check is not a replay.

## Review readiness

Triage scope and readiness before detailed review. Assess the actual change and
the contributor's responses; credentials, writing style and AI detectors are
not evidence of understanding. When readiness is unclear, ask a few concrete
questions about the claim, assumptions, proof approach or use of existing APIs.
Do not require knowledge of tactic internals or unrelated expertise. Apply these
standards equally to contributor and maintainer work, with or without AI.

Distinguish bounded learning drafts from unexplained submissions. A contributor
may request help on a specific gap; resolve uncertainties affecting correctness
or intended meaning before merging. Participating collaborators can collectively
cover the work; identify their respective parts. Offer proportionate guidance
without undertaking to reconstruct a development.

Judge size by review burden, not a line limit. A large mechanical edit may have
a narrow purpose and clear validation. Agree on review stages for substantial
mathematical developments, separating independent concerns and useful intermediate
results. Seek an initial focused submission and feedback before a series; many
simultaneous PRs do not reduce the burden of unexplained work.

Maintainers may defer or close submissions whose scope or unexplained content
prevents meaningful review, without a line-by-line audit or repair.
Give a brief, specific reason and an actionable next step: narrow the scope,
explain a key argument, involve a knowledgeable collaborator or agree on a review
plan. Deferral for scope or capacity is not a finding of mathematical error.
Draft status does not exempt bulk work from these requirements. Repeated disregard
after clear guidance and a warning may justify contribution restrictions.

Before merging substantial mathematical changes, record the human reviewer,
reviewed revision and scope in the PR. Review must cover the changed statements,
essential assumptions and intended interpretation. This applies equally to
maintainer-authored work. AI review and passing CI do not establish that review.
If expertise is unavailable, defer the change. Update the review record when
subsequent edits change the reviewed mathematics. Enable automatic merge only
after the applicable review is complete; checks then remain a final gate.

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

The [build guide](../docs/BUILDING.md#publication-and-website) documents local
assembly. Generated files remain ignored and do not require follow-up commits.

## Repository setup

Pushing files does not copy GitHub settings. For a replacement repository,
configure the merge policy, labels, branch protection and Actions permissions,
then put the issue forms, PR template and contribution guide on `main`. Before
opening contributions, verify the required CI checks. Resolve infrastructure
failures without bypassing proof or deployment checks.
