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

This checks the library, tests, and axiom audit. See the
[library guide](formalization/README.md) and the
[build guide](docs/BUILDING.md) for the paper and documentation.

## Contributing

Corrections and contributions are welcome. See the [contribution guide](CONTRIBUTING.md).

## Citation and licensing

Citation information is provided in [CITATION.cff](CITATION.cff).
Code is licensed under [Apache-2.0](LICENSE); the paper is licensed under
[CC BY 4.0](LICENSE-PAPER). See [licensing details](LICENSES.md) for scope
and third-party notices.

## AI assistance

ChatGPT and Codex assisted with research, writing, and software development.
Details are given in the [acknowledgements](paper/sections/acknowledgment.tex).
