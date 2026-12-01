# AOCM API reference

This isolated Lake package pins doc-gen4 to the release matching AOCM's Lean
version. It does not change the main library's dependencies or proofs.
`Export.lean` loads the compiled AOCM environment and calls doc-gen4's default
`moduleToHtml` and `htmlOutputIndex` renderers. The published pages use the
upstream layout, CSS, scripts, module sidebar, search and instance lists.
The project site does not wrap or restyle them. The reference documents AOCM; imported
library declarations link to the upstream mathlib reference. Export preparation
only resolves those external links and links to generated implementation helpers.

## Regenerate

For initial publication assembly, follow the
[build guide](../../docs/BUILDING.md#publication-and-website). It reuses matching
dependencies from the verified Lean library. The committed Lake manifest pins
the documentation dependencies; do not update the parent library's pins for the
website.

To regenerate the reference afterward, commit reviewed source changes so
declaration links identify those sources, then run from the repository root:

```sh
npm run export:api --prefix website
```

The exporter writes `website/reference/api.tar.gz` and its manifest as ignored
build artifacts. CI regenerates them from the checked-out source revision.
Every website build verifies the archive checksum and source hashes; stale data
cause a build failure. The reference is rendered from compiled declaration
types.

Build the complete website using the [build guide](../../docs/BUILDING.md#publication-and-website).
The published site is mounted at `documentation/`. Its CSS and JavaScript are
checked against doc-gen4's original assets. The [verification build](../../docs/BUILDING.md)
generates `validation/last-run.json` and `validation/axioms.json` under
`formalization/`, including declarations that doc-gen4 omits from the
reader-facing reference.
