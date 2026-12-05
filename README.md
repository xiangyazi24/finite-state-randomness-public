# Finite-state randomness and automata in Lean 4

This library formalizes results on normal numbers, finite-state selection and gambling, finite-state dimension, multi-head automata, and algorithmic thermodynamics.
The paper catalogue gives each result's Lean declaration, module, and hypotheses. [Papers](docs/PAPERS.md) · [Errata](docs/ERRATA.md) · [Proof deviations](docs/DEVIATIONS.md) · [Library index](docs/INDEX.md)

| Area | Main results | Library |
|---|---|---|
| Normality, selection, and gambling | Agafonov's selection theorem, the Schnorr–Stimm dichotomy, the Kamae–Weiss theorem, and Kamae's characterization of normality-preserving selections on finite and compact metric alphabets | [Agafonov](Agafonov), [Kamae1973](Agafonov/Kamae1973) |
| Finite-state dimension | The lossless compression characterization, ordinary and strong dimension via aligned block entropy, and dimension bounds from asymptotic divergence | [FSD](Agafonov/FSD), [Agafonov](Agafonov) |
| Wall's theory of normal numbers | Class II and digit normality, the countable-base metric theorem for Class V, and the greedy de Bruijn construction | [Wall1949](Agafonov/Wall1949) |
| Normality and random matrix products | Exponential convergence along normal inputs, the probabilistic betting characterization of normality, and exact classification of strongly connected superfair families with algebraic entries | [MatrixNormality](Agafonov/MatrixNormality) |
| Multi-head finite-state dimension | The strict head hierarchy, finite-union instability at each fixed head count of at least two, and finite-union stability after taking the infimum over head counts | [Multi-head gamblers](Agafonov/MultiheadGambler.lean) |
| Multi-head languages and data independence | Strict deterministic and nondeterministic head hierarchies, characterizations of L and NL, canonical-address logarithmic-time completeness, and the five-head collapse with polynomial advice | [YaoRivest](Agafonov/YaoRivest), [MultiheadLanguage](Agafonov/MultiheadLanguage), [Holzer](Agafonov/Holzer) |
| Algorithmic thermodynamics | The pushdown half-barrier and sharpness, affine selection criteria, adaptive multi-head selection and separation, matrix and tropical pressure transitions, and Gibbs likelihood convergence | [Library index](docs/INDEX.md) |
| Finite-state independence and transducers | Normality via incompressibility, independence via selection across alphabet sizes and shuffling on a common alphabet, and computable pairs of independent normal streams for alphabets of size at least two | [Becher](Agafonov/Becher) |

## Build

The repository pins the [Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json). Run the following commands from the repository root.

```sh
lake exe cache get
lake build Agafonov DoobSelection
```

## License

Apache License 2.0. Copyright 2026 Xiang Huang. [LICENSE](LICENSE) · The adapted MOD3 code is described in the [third-party notice](docs/THIRD-PARTY.md).
