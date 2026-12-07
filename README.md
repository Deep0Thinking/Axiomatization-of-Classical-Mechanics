# AOCM

**Hilbert's Sixth Problem: Axiomatization of Classical Mechanics**

An axiomatic formal framework for classical mechanics, with formalization in Lean 4.

[Project website](https://deep0thinking.github.io/Axiomatization-of-Classical-Mechanics/)

## Build

Install Lean through elan, then run:

```sh
cd formalization
lake exe cache get
lake build
```

This builds the library, interface tests and axiom audit.

## Contributing

All contributions are welcome. See [Contributing](CONTRIBUTING.md).

## Cite this work

Cite the manuscript revision you used. Metadata is available in
[CITATION.cff](CITATION.cff).

```bibtex
@misc{liu2026aocm,
  author = {Liu, Louis (Yiyang)},
  title = {Hilbert's Sixth Problem: Axiomatization of Classical Mechanics},
  year = {2026},
  version = {2026-11-30},
  note = {Preprint, revision 30 November 2026.},
  url = {https://deep0thinking.github.io/Axiomatization-of-Classical-Mechanics/paper.html}
}
```

## Licensing

Code is licensed under [Apache-2.0](LICENSE); the paper is licensed under
[CC BY 4.0](LICENSE-PAPER). See [licensing details](LICENSES.md) for scope
and third-party notices.

## AI assistance

ChatGPT and Codex assisted with research, writing, and software development.
Details are given in the [acknowledgements](paper/sections/acknowledgment.tex).
