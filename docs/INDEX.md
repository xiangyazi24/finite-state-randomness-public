# Documentation and library index

- Find a numbered result, its Lean module, and the hypotheses under which it can be cited in the [paper catalogue](PAPERS.md). The catalogue also records which variants remain open.
- Find source defects, counterexamples, and formal corrections in [Errata](ERRATA.md). Entries name directly checked counterexamples or the Lean statements and theorems for the corresponding corrections.
- Find alternate arguments and their scope in [Proof deviations](DEVIATIONS.md).
- Read the [Kamae–Weiss tutorial](tutorial-en/kamae-weiss-tutorial-en.md) for a proof of normality preservation by rules with finitely many accepting residual classes and proper output.

## Library

| Location | Contents |
|---|---|
| [Agafonov.lean](../Agafonov.lean) | Imports for the main library |
| [Agafonov](../Agafonov) | Normality, finite selectors, finite-state betting, divergence and multi-head gambling. Start with [AgafonovTheorem](../Agafonov/AgafonovTheorem.lean), [KamaeWeissTheorem](../Agafonov/KamaeWeissTheorem.lean), or [MultiheadGambler](../Agafonov/MultiheadGambler.lean). |
| [Kamae1973](../Agafonov/Kamae1973) | Empirical profiles, complete determinism, and selection on finite and compact metric alphabets |
| [FSD](../Agafonov/FSD) | Gales, accounts, compression, and block entropy. See the catalogue's inventories for Dai–Lathrop–Lutz–Mayordomo and Bourke–Hitchcock–Vinodchandran. |
| [Wall1949](../Agafonov/Wall1949) | Digit expansions, uniform distribution, and de Bruijn cycles |
| [MatrixNormality](../Agafonov/MatrixNormality) | Probabilistic betting automata and random matrix products |
| [Algthermo](../Agafonov/Algthermo) | Storage, pressure, adaptive gamblers, and selection |
| [MultiheadLanguage](../Agafonov/MultiheadLanguage), [YaoRivest](../Agafonov/YaoRivest), [Holzer](../Agafonov/Holzer) | Multi-head automata for finite words, agreement at defined times and with padding, and complexity classes with and without advice. |
| [Becher](../Agafonov/Becher) | Serial transducers, compression units, fairness, and the construction of independent normal streams. |
| [DoobSelection](../doob-selection/DoobSelection) | Measure theory for partial and almost-surely infinite selection |
