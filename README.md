# Finite-state randomness and automata in Lean 4

This library formalizes results on normal numbers, finite-state selection and gambling, finite-state dimension, and multi-head automata. It uses Lean `v4.31.0-rc2` and Mathlib revision `96fd0fff3b8837985ae21dd02e712cb5df72ec05`, pinned in `lean-toolchain` and `lake-manifest.json`.

## What is formalized

The [paper catalogue](docs/PAPERS.md) covers 18 publications and manuscripts, plus the algorithmic thermodynamics framework. Look up a result by its number in the source to find its Lean declaration, proof scope, and any open variant. The counts below refer to catalogue result rows and include corrected or restricted versions. The [errata](docs/ERRATA.md) state the source defects and their corrections. The [proof deviations](docs/DEVIATIONS.md) describe alternate arguments and their coverage. The [index](docs/INDEX.md) maps the library and the documentation.

| Area | Library location | Coverage |
|---|---|---|
| Normality, finite-state selection and gambling | [Agafonov](Agafonov) and [Kamae1973](Agafonov/Kamae1973) | Agafonov (2), Schnorr–Stimm (4), Kamae–Weiss (1), Kamae (14), and *Selection and Agafonov's Theorem* (3). Coverage includes Kamae's finite and compact metric alphabet characterizations. |
| Finite-state dimension, divergence and strong dichotomy | [FSD](Agafonov/FSD) and the ADSD modules in [Agafonov](Agafonov) | 39 of the 40 indexed Dai–Lathrop–Lutz–Mayordomo results, including corrected forms, and 15 of the 32 indexed Bourke–Hitchcock–Vinodchandran results. All eight catalogue rows for *Asymptotic Divergences and Strong Dichotomy* have proofs with the documented corrections. |
| Normal numbers in the sense of Wall | [Wall1949](Agafonov/Wall1949) | 14 rows, including Theorems 1–9, corrected auxiliary arguments, and the Class V integer-translation counterexample. |
| Normality by automata and random matrix products | [MatrixNormality](Agafonov/MatrixNormality) | 39 result rows, including exponential convergence, the expected-capital characterization, and an exact algebraic classifier. The EXPSPACE bound remains outside the formalization. |
| Multi-head finite-state dimension and algorithmic thermodynamics | The Multihead modules in [Agafonov](Agafonov) and [Algthermo](Agafonov/Algthermo) | Six result rows, including the existential strict hierarchy, fixed-head union instability, and union stability after taking the infimum over heads. The framework has proofs of 40 of 80 propositions. |
| Multi-head language hierarchies and data independence | [MultiheadLanguage](Agafonov/MultiheadLanguage), [YaoRivest](Agafonov/YaoRivest), and [Holzer](Agafonov/Holzer) | Yao–Rivest (four numbered theorems and a consequence), Ďuriš–Královič–Pardubská (15 of 17), Holzer (27), and Petersen (two dedicated proofs and one consequence). The catalogue specifies the trajectory conventions and reduction classes. |
| Finite-state independence and transducers | [Becher](Agafonov/Becher) | Becher–Carton–Heiber (10 of 16), Becher–Heiber (5), and Álvarez–Becher–Carton (16). Coverage includes a computable pair of independent normal streams on each alphabet of size at least two. |

The [English tutorial](docs/tutorial-en/kamae-weiss-tutorial-en.md) develops the Kamae–Weiss theorem. The catalogue gives reasons for the open variants and identifies source results that are outside the formalization.

## Building

```sh
lake exe cache get
lake build Agafonov DoobSelection
```

`Agafonov` is Lake's default target. `DoobSelection` is the selection measure theory library. The build configuration passes `-j 1 -M 3072` to Lean for both libraries. The umbrella module and focused theorem checks were run during development. The documented standard axioms for the checked headline theorems are `propext`, `Classical.choice`, and `Quot.sound`.

## License

Apache License 2.0. See [LICENSE](LICENSE). Copyright 2026 Xiang Huang.
