# Project website

The Jekyll/Cayman site publishes the manuscript, coverage, Verso Blueprint and
native doc-gen4 reference. Paper links target the complete manuscript. Use the
[maintainer publication procedure](../.github/MAINTAINERS.md#local-publication)
for dependency setup and initial assembly.

For an existing verified build, run from the repository root:

```sh
npm run build --prefix website
npm run check --prefix website
npm run preview --prefix website
```

Preview at <http://127.0.0.1:4321/Axiomatization-of-Classical-Mechanics/>.
Build validates input freshness; check inspects the rendered site.

## Sources

- `_config.yml`, `_data/navigation.yml`, `_layouts/` and `_includes/` define
  metadata and navigation; `index.md`, `paper.md` and `coverage.html` are the pages.
- `assets/` holds styles, coverage filters and required licenses.
- `scripts/` prepares data, builds the site and checks links, manuscript
  destinations, coverage filters and native documentation.

Coverage reads checked inventories from `coverage/generated/`; see the
[authored inputs](../coverage/README.md). Mapped paper results, additional library
declarations and prose context have distinct meanings. References are excluded
by default in the Type filter.

[Blueprint](../formalization/verso/README.md) and
[API reference](../formalization/docbuild/README.md) retain native navigation and
search. Build data, documentation archives, dependencies and site output are
ignored. `verification.json` publishes the checked revision and generated records.
See [deployment operations](../.github/MAINTAINERS.md#actions-and-publication).
