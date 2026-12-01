# Project website

The site uses Jekyll with Cayman. It provides the manuscript, topic coverage,
Verso Blueprint and the default doc-gen4 API documentation. All paper links
refer to the complete manuscript, including links to individual blocks.

## Build and preview

Install the dependencies in the [build guide](../docs/BUILDING.md#publication-and-website).
From a committed, reviewed source revision:

```sh
python3 scripts/build_publication.py --trusted-local
npm run preview --prefix website
```

Open <http://127.0.0.1:4321/Axiomatization-of-Classical-Mechanics/>.
The publication command verifies Lean, replays the library with Comparator,
builds the paper and derives its coverage and documentation. For an existing
verified build, `npm run build --prefix website` rebuilds the project pages and
checks that its inputs remain current. `npm run check --prefix website` checks
the rendered site.

## Sources

- `_config.yml`, `_data/navigation.yml`, `_layouts/` and `_includes/` define
  site metadata and navigation.
- `index.md`, `paper.md` and `coverage.html` define the project pages.
- `assets/` contains styles, coverage filters and required licenses.
- `scripts/` prepares data, builds the site and checks links, manuscript
  destinations, coverage filters and native documentation.

Coverage uses the generated inventories in `coverage/generated/`. Their reviewed
inputs are `coverage/topics.json`, `coverage/references.json` and the paper-to-Lean
map. Mapped paper results, additional library declarations and prose context
retain distinct meanings. References are excluded by default in the Type filter.

The [Blueprint](../formalization/verso/README.md) and
[API reference](../formalization/docbuild/README.md) retain their native navigation
and search. Build data, documentation archives, downloaded dependencies and the
site output are ignored by Git. `verification.json` publishes the checked revision
and its generated verification records alongside the manuscript.

Ordinary Lean-only pull requests do not build this website. Changes to publication
inputs receive a complete preview build; canonical `main` builds and deploys a
verified site to GitHub Pages. Pull requests never deploy. See the
[maintainer workflow](../.github/MAINTAINERS.md#actions-and-publication).
