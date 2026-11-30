# Project website

The site uses Jekyll with Cayman. It provides the manuscript, topic coverage,
Verso Blueprint and the default doc-gen4 API documentation. All paper links
refer to the complete manuscript, including links to individual blocks.

## Build and preview

Install the dependencies and matching Lean package caches listed in the
[build guide](../docs/BUILDING.md#documentation-and-website). From a committed
source revision, run:

```sh
npm run export:api --prefix website
npm run export:blueprint --prefix website
npm run build --prefix website
npm run preview --prefix website
```

Open <http://127.0.0.1:4321/Axiomatization-of-Classical-Mechanics/>.
Regenerate documentation after its inputs change; rebuild after page changes.
`npm run check --prefix website` checks an existing build.
The API export compiles the AOCM library before generating its documentation.

## Sources

- `_config.yml`, `_data/navigation.yml`, `_layouts/` and `_includes/` define
  the site metadata and navigation.
- `index.md`, `paper.md` and `coverage.html` define the project pages.
- `assets/` contains the project palette, coverage filters and required licenses.
- `scripts/` prepares the data, builds the site and checks links, PDF destinations,
  coverage filters and native documentation.
- `reference/` is an ignored output directory for native documentation archives
  and their verification manifests.

The website reads `coverage/topics.json`, `coverage/references.json` and the paper-to-Lean map. It distinguishes
mapped paper results from additional library declarations; prose and remarks do
not inherit proof status. The full manuscript is the only distributed PDF.

Coverage includes the cited bibliography as the Reference type, excluded by
default. Type options cycle through unrestricted, included and excluded;
Reset restores the default exclusion. References have no importance rating or
Lean proof status. Their numbers and citation pages are checked against the
complete manuscript during each website build.

Native documentation is retained with its own navigation and search. Blueprint
uses its Modern preset; reader-selected styles remain available. See the
[Blueprint guide](../formalization/verso/README.md) and
[doc-gen4 guide](../formalization/docbuild/README.md) to regenerate the archives.

Build data, native documentation archives, downloaded dependencies and `dist/`
are ignored. The website workflow generates and checks the complete site, then
deploys `website/dist/` from `main` in the canonical repository to GitHub Pages.
Pull requests run the build and checks without deployment.
CI shares dependency checkouts between the library and documentation packages
when their pinned sources match, avoiding duplicate mathlib caches.

While the repository is private, maintainers may deploy an already checked local
site with the workflow's `prebuilt` option. This uses a temporary local runner
and does not repeat the Lean or documentation builds. See the
[deployment instructions](../.github/MAINTAINERS.md#local-deployment).
