# Verso Blueprint

This isolated package provides the mathematical reading pages, Lean previews,
dependency graph and progress summary using
[Verso Blueprint](https://github.com/leanprover/verso-blueprint).
It imports the AOCM library at `..`; the library has no Verso dependency.

## Sources

`paper/content.tex` and `paper/sections/technical-support.tex` supply the text.
`formalization/paper-map.json` records the reviewed declaration associations;
`status.json` supplies checked locations. From the repository root, run
`python3 scripts/generate_verso_blueprint.py` to regenerate
`AOCMVerso/Chapters/`, `Declarations/`, `Registry.lean`, `References.lean`
and `Blueprint.lean`. These generated files are ignored by Git; edit their source inputs.

The reader retains manuscript block types, proofs and exact numbering.
Paper links target the complete `output/pdf/aocm.pdf`.
`Support.lean`, `AOCMVersoMain.lean` and `assets/aocm.css` provide the
presentation integration; native code panels, graph and proof status come
from Verso Blueprint. This package generates HTML only.

The pinned revision infers direct references between mapped declarations.
Unmapped helper declarations are not traversed. All associations are registered
before inference, including forward references and multiple associations.
The graph describes the formal proof dependencies; it does not measure
mechanics coverage or establish minimal hypotheses. The separate Coverage page
lists topics and manuscript locations. The full-library audit remains
authoritative for admission dependencies.

## Build and export

After initial publication assembly using the
[build guide](../../docs/BUILDING.md#publication-and-website), these commands
rebuild and inspect the Blueprint from this directory:

```sh
LEAN_NUM_THREADS=2 lake exe vbp discover
LEAN_NUM_THREADS=2 lake exe vbp build
lake exe vbp query node 'lean:AOCM.EvolutionModel'
lake exe vbp check
```

The output is `_out/site/html-multi/`. Two workers limit memory use.
The package pins Lean 4.35.0 and the matching Verso Blueprint revision
`d3f20dc2ffd44fc3e9c2f043091869d7a17aa2b8`. Upstream linter and missing-field-docstring warnings are distinct from
the mathematical library's validation.

Commit reviewed mathematical sources before exporting: declaration links
must identify the exact source revision. From the repository root:

```sh
npm run export:blueprint --prefix website
```

The exporter writes `website/reference/blueprint.tar.gz` and a manifest of
input and output hashes as ignored build artifacts. CI regenerates them from
the checked-out source revision. Website builds validate and unpack the output.
Generate the API reference and build the complete website as described in the
[build guide](../../docs/BUILDING.md#publication-and-website). The preview is at
<http://127.0.0.1:4321/Axiomatization-of-Classical-Mechanics/blueprint/>.

## Rendering

The reader defaults to the upstream `modern` preset and retains its style
selector. Local styles support paper headings, links, navigation and overflow;
fonts, colours and block appearance use upstream styles.

Graphviz layout runs in a bundled `@hpcc-js/wasm` 2.20.0 worker. Its script tag
is required: d3-graphviz 5.6.0 otherwise falls back to synchronous layout.
The export disables graph animations and opens the native section overview.
The full graph and all inferred edges remain available.

The exporter also supplies missing language and heading anchors and removes
machine-local source paths. Marked 11.1.1 is vendored with its license and
original integrity hash for offline previews. Required third-party notices
remain in `assets/vendor/`.
