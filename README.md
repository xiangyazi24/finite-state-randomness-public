# Normal Numbers and Finite-State Dimension in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24908197.svg)](https://doi.org/10.5281/zenodo.24908197)

A Lean 4 formalization of normal numbers and finite-state dimension: selection rules that preserve normality, finite-state gambling and its compression and divergence characterizations, Wall's theory of normal numbers, normality and random matrix products, multi-head and pushdown dimension, and finite-state independence of normal sequences. The library is built on Mathlib and has about 433,000 lines of Lean in about 1,940 modules. Every declaration depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; in particular the library contains no `sorry`.

The paper catalogue gives each result's Lean declaration, module, and hypotheses. [Papers](docs/PAPERS.md) · [Errata](docs/ERRATA.md) · [Proof deviations](docs/DEVIATIONS.md) · [Library index](docs/INDEX.md)

| Area | Main results | Library |
|---|---|---|
| Normality, selection, and gambling | Agafonov's selection theorem (1968), the Schnorr–Stimm dichotomy (1972), the Kamae–Weiss selection theorem (1975), and Kamae's characterization of normality-preserving selections on finite and compact metric alphabets (1973) | [Agafonov](Agafonov), [Kamae1973](Agafonov/Kamae1973) |
| Finite-state dimension | The lossless compression characterization, ordinary and strong dimension via aligned block entropy, and dimension bounds from asymptotic divergence | [FSD](Agafonov/FSD), [Agafonov](Agafonov) |
| Wall's theory of normal numbers | Class II and digit normality, the countable-base metric theorem for Class V, and the greedy de Bruijn construction | [Wall1949](Agafonov/Wall1949) |
| Normality and random matrix products | Exponential convergence along normal inputs, the probabilistic betting characterization of normality, exact classification of strongly connected superfair families with algebraic entries, and a deterministic exponential-space machine for the classifier | [MatrixNormality](Agafonov/MatrixNormality), [ClassifierMachine](Agafonov/MatrixNormality/ClassifierMachine) |
| Multi-head finite-state dimension | The strict head hierarchy, finite-union instability at each fixed head count of at least two, and finite-union stability after taking the infimum over head counts | [Multi-head gamblers](Agafonov/MultiheadGambler.lean) |
| Pushdown and adaptive gamblers (algorithmic thermodynamics) | The pushdown half-barrier and sharpness, affine selection criteria, adaptive multi-head selection and separation, matrix and tropical pressure transitions, and Gibbs likelihood convergence | [Algthermo](Agafonov/Algthermo) |
| Finite-state independence and transducers | Normality via incompressibility, independence via selection across alphabet sizes and shuffling on a common alphabet, and computable pairs of independent normal streams for alphabets of size at least two | [Becher](Agafonov/Becher) |

## Verification

`verification/LibraryAxiomScan.lean` walks every declaration of the library and every constant that their types and proofs use, and prints the axioms it meets. On this tree it scans 45,601 declarations and visits 146,825 constants (including those from Mathlib and Lean core) and meets only `propext`, `Classical.choice` and `Quot.sound`. To rerun it, build the library and run `lake env lean -M 6144 verification/LibraryAxiomScan.lean`; the scan loads the whole library and needs a memory limit above the 4096 MB used for building a single module.

## Build

The repository pins the [Lean toolchain](lean-toolchain) and the Mathlib, CSLib and lean-canny revisions in [lake-manifest.json](lake-manifest.json). Run the following commands from the repository root. A cold build of the whole library takes an hour or more.

```sh
lake exe cache get
lake build Agafonov DoobSelection
```

## Citation

To cite the library, use the BibTeX entry below, or the "Cite this repository" button on the GitHub page (from [CITATION.cff](CITATION.cff)). The DOI is the concept DOI of the Zenodo archive: it always resolves to the latest release. Each release also has its own version DOI, listed on the [Zenodo page](https://doi.org/10.5281/zenodo.24908197); cite that one when a result must be tied to an exact version.

```bibtex
@software{huang2026finitestate,
  author    = {Huang, Xiang},
  title     = {Normal Numbers and Finite-State Dimension in {Lean}~4},
  year      = {2026},
  version   = {0.2.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24908197},
  url       = {https://github.com/xiangyazi24/finite-state-randomness-public}
}
```

## License

Apache License 2.0. Copyright 2026 Xiang Huang. [LICENSE](LICENSE) · Adapted and required third-party code (MOD3, CSLib, lean-canny) is described in the [third-party notice](docs/THIRD-PARTY.md).
