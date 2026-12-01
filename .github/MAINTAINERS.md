# Repository maintenance

Review the mathematical changes and verification results before merging. Use
merge commits and delete merged topic branches. Publication assembly builds the
paper and website from the resulting commit on `main`.

## Contribution review

Accept focused source-only pull requests. Contributors are not responsible for
refreshing generated PDFs, audit reports, coverage locations or Blueprint
chapters. Missing generated files alone do not make a contribution a draft.

Review changes to public definitions, hypotheses, conclusions, independent
contracts and verification policy explicitly. The paper map and topic
descriptions are authored claims: generated reports cannot establish their
mathematical correctness. Coordinate affected manuscript updates when a PR
changes a statement represented in the paper. Supporting library results need
not each appear in the manuscript.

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

Retain the existing issue labels. Use `good first issue` for bounded tasks with
identified files, an expected result and a verification command; use `help wanted`
for other tasks open to contributors. Questions can use Issues. Discussions,
the wiki and project boards remain disabled initially.

## Branch protection

[branch-protection.json](branch-protection.json) specifies the policy for `main`:
pull requests, current successful `structure`, `lean`, `paper`, and `website`
checks, resolved conversations, and no force pushes or branch deletion. The
policy includes administrators. Committing this file does not activate it.

The independent approval count is zero while the project has one maintainer:
an author cannot approve their own PR. Contributor PRs still receive maintainer
review. Set the count to one when a second maintainer can review the owner's work.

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
