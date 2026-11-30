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

The committed Lake manifest pins the documentation dependencies. From this
directory, fetch the matching mathlib cache and build the exporter:

```sh
lake exe cache get
lake build aocm-export
```

Do not update the parent library's pinned dependencies for the website. Commit
reviewed source changes before exporting so declaration links identify those
sources. From the repository root:

```sh
npm run export:api --prefix website
```

The exporter writes `website/reference/api.tar.gz` and its manifest as ignored
build artifacts. CI regenerates them from the checked-out source revision.
Every website build verifies the archive checksum and source hashes; stale data
cause a build failure. The reference is rendered from compiled declaration
types.

Build the complete website using the [build guide](../../docs/BUILDING.md#documentation-and-website).
The published site is mounted at `documentation/`. Its CSS and JavaScript are
checked against doc-gen4's original assets. The repository records the
[full-library audit](../validation/last-run.json) and its
[checked declaration inventory](../validation/axioms.json), including declarations
that doc-gen4 omits from the reader-facing reference.
