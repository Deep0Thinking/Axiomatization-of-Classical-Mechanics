# Repository maintenance

Use merge commits and delete merged topic branches. Automatic merging is
disabled; the maintainer reviews the mathematical statements and verification
results before merging. The website workflow regenerates documentation from
the resulting commit on `main`.

## Contributions

Follow the [contribution workflow](../CONTRIBUTING.md#generated-files-and-review).
Contributors update source inputs and tracked verification records; CI generates
the API reference and Blueprint as build artifacts. Review changes before
running contributor code, and keep all required checks in place for the final
merge.

Retain the existing issue labels. Apply `good first issue` only to bounded tasks
that identify the relevant files, expected outcome and verification command;
use `help wanted` for other tasks open to contributors. Curate a few such issues
when public contributions open. Questions can use Issues; Discussions, the wiki
and project boards remain disabled initially.

## Branch protection

[branch-protection.json](branch-protection.json) specifies the policy for `main`:
pull requests, current successful `structure`, `lean`, `paper`, and `website`
checks from GitHub Actions, resolved conversations, and no force pushes or
branch deletion. The policy includes administrators. It is a configuration
payload, not a workflow; committing it does not activate GitHub protection.

The independent approval count is zero while the project has one maintainer:
an author cannot approve their own pull request. Contributor pull requests
still receive maintainer review. Set the count to one when a second maintainer
can review the owner's changes.

Apply the policy when the repository's GitHub plan and visibility support it:

```sh
gh api --method PUT repos/Deep0Thinking/Axiomatization-of-Classical-Mechanics/branches/main/protection \
  --input .github/branch-protection.json
```

## Actions

Keep default workflow tokens read-only and permission to approve pull requests
disabled. Only the deployment jobs receive Pages and OIDC write permissions.
Keep Dependabot alerts enabled; dependency changes receive normal review.
For a public repository, require approval before running workflows from any
external contributor. GitHub does not allow this public-fork policy to be set
while the repository is private; apply it when publication is authorized:

```sh
gh api --method PUT repos/Deep0Thinking/Axiomatization-of-Classical-Mechanics/actions/permissions/fork-pr-contributor-approval \
  -f approval_policy=all_external_contributors
```

Private fork workflows remain disabled. The website workflow deploys only checked
`website/dist/` artifacts from `main` in the canonical repository. Pull requests
and forks cannot upload deployment artifacts or run the deployment job. Deployments
are serialized and use the `github-pages` environment; restrict that environment
to `main`. Configure Pages to use GitHub Actions as its source. Keep required
workflows free of path filters so every pull request reports all required checks.

## Local deployment

While the repository is private, the website workflow accepts `prebuilt: true`
to publish a locally verified site without using a GitHub-hosted runner. The
normal build remains the default. This option is restricted to manual dispatch
on canonical `main`; pull requests and public repositories cannot use it.

Build the site and run `python3 scripts/check_public_release.py` from the exact
committed revision to deploy. Register an ephemeral runner with only the custom
label `aocm-pages` (`--ephemeral --no-default-labels --labels aocm-pages`), without
installing a persistent service. On macOS, the runner needs GNU tar (`gtar`).
Before starting the runner, copy the checked `website/dist/` to
`$RUNNER_WORKSPACE/../aocm-pages/site` and write the commit SHA to the sibling
`revision` file. Then dispatch:

```sh
gh workflow run website.yml --ref main -f prebuilt=true
```

The job checks the staged revision, uploads only that site, and deploys it using
the protected `github-pages` environment. Confirm the live result, then remove
the temporary runner files and staged site. The artifact expires after one day.
Self-hosted compute is free; artifact storage remains subject to GitHub's
allowance. Keep the account's spending budget unchanged.

## Repository setup

Repository settings and labels are not copied by pushing Git files. For a new
repository, configure the merge policy, labels, branch protection and Actions
settings above. Put the issue forms, PR template and contribution guide on
`main`; GitHub uses the default branch for the issue chooser.

Before opening contributions, verify that all required CI jobs run and pass.
Resolve infrastructure failures without bypassing required checks.
