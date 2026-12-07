# Papers and numbered results

The tables give the Lean declarations and modules for numbered results. Each scope note states the hypotheses or conventions used in Lean. See [Errata](ERRATA.md) for source corrections and [Proof deviations](DEVIATIONS.md) for alternative arguments.

## Normal numbers, selection and finite automata

### Agafonov (1968)

V. N. Agafonov, *Normal Sequences and Finite Automata*, Soviet Mathematics Doklady 9(2), 324–325 (1968). Translated from Doklady Akademii Nauk SSSR 179(2), 255–256. [English translation](https://xianghuang.org/mypages/notes/files/agafonov.pdf).

| Result | Lean declaration and module |
|---|---|
| Finite-state selection preserves normality when the output is infinite | `agafonov` and `existsUnique_normal_output` in [AgafonovTheorem](../Agafonov/AgafonovTheorem.lean) |
| Full-support Bernoulli extension | `weighted_agafonov` and `existsUnique_weightedNormal_output` in [WeightedAgafonov](../Agafonov/WeightedAgafonov.lean) |

The weighted theorem uses a full-support Bernoulli law on a finite alphabet. [Proof deviations](DEVIATIONS.md#normality-and-selection)

### Schnorr and Stimm (1972)

Claus-Peter Schnorr and H. Stimm, *Endliche Automaten und Zufallsfolgen*, Acta Informatica 1, 345–359 (1972). [DOI](https://doi.org/10.1007/BF00289514).

| Result | Lean declaration and module |
|---|---|
| Fair finite-state betting on normal input gives eventual constant capital or exponential loss | `schnorr_stimm_dichotomy` in [SchnorrStimm](../Agafonov/SchnorrStimm.lean), `uniform_schnorr_stimm_dichotomy` in [PresentationSchnorrStimm](../Agafonov/PresentationSchnorrStimm.lean) |
| Weighted characterization and a fixed rational positive-wager winner on nonnormal input | `weighted_schnorr_stimm_iff` and `exists_rational_weighted_exponential_gain` in [WeightedSchnorrStimm](../Agafonov/WeightedSchnorrStimm.lean) |
| Lemma 4.5, equation (4.7), normality through window and suffix frequencies | `weighted_niven_suffix_equivalence` in [NivenSourceConventions](../Agafonov/NivenSourceConventions.lean) |
| Limiting state and letter occupation frequencies | `exists_normal_stateLetter_frequencies_inclusive` in [WeightedStateFrequencies](../Agafonov/WeightedStateFrequencies.lean) |

The fair betting model allows zero wagers. The presentation theorem uses the paper's uniform betting model. [Errata](ERRATA.md#schnorr-and-stimm-1972) · [Proof deviations](DEVIATIONS.md#normality-and-selection)

### Kamae and Weiss (1975)

Teturo Kamae and Benjamin Weiss, *Normal Numbers and Selection Rules*, Israel Journal of Mathematics 21(2–3), 101–110 (1975). [DOI](https://doi.org/10.1007/BF02760789).

| Result | Lean declaration and module |
|---|---|
| Main theorem, pp. 101–102, proper selection by a rule with finitely many accepting residual classes | `kamae_weiss`, `kamae_weiss_source`, `kamae_weiss_uniform` in [KamaeWeissTheorem](../Agafonov/KamaeWeissTheorem.lean) |

The properness bound allows unbounded gaps between selected positions. [Errata](ERRATA.md#kamae-and-weiss-1975) · [Proof deviations](DEVIATIONS.md#normality-and-selection)

### Kamae (1973)

Teturo Kamae, *Subsequences of Normal Sequences*, Israel Journal of Mathematics 16(2), 121–149 (1973). [DOI](https://doi.org/10.1007/BF02757864).

| Result | Lean declaration and module |
|---|---|
| Lemma 2.1, splicing with a zero-density boundary | `splice_preserves_stochastic` in [SpliceLemma](../Agafonov/Kamae1973/SpliceLemma.lean) |
| Theorem 1, realization of an ergodic limit law | `ergodic_limit_realized_near` in [ErgodicRealization](../Agafonov/Kamae1973/ErgodicRealization.lean) |
| Theorem 2 and its stochastic realization consequence | `joining_lift_along` in [JoiningRealization](../Agafonov/Kamae1973/JoiningRealization.lean), `joining_lift_along_stochastic` in [JoiningStochasticLift](../Agafonov/Kamae1973/JoiningStochasticLift.lean), `exists_stochastic_realization` in [StochasticRealization](../Agafonov/Kamae1973/StochasticRealization.lean) |
| Lemma 3.1, a correlated joining at positive entropy | `correlatedJoining` in [CorrelatedJoining](../Agafonov/Kamae1973/CorrelatedJoining.lean) |
| Lemma 3.2, disjointness from a Bernoulli law at entropy zero | `zeroEntropy_disjoint` in [ZeroEntropyDisjoint](../Agafonov/Kamae1973/ZeroEntropyDisjoint.lean) |
| Theorem 3, the collective condition implies complete determinism | `collectiveImpliesCD` in [CollectiveImpliesCD](../Agafonov/Kamae1973/CollectiveImpliesCD.lean) |
| Lemma 4.1, preservation of normality | `preservation` in [Preservation](../Agafonov/Kamae1973/Preservation.lean) |
| Lemma 4.2 and (4.24), return-gap profiles and Abramov's formula | `cappedGap_induced_profile_of_growth` in [InducedProfileGrowth](../Agafonov/Kamae1973/InducedProfileGrowth.lean), `abramov_entropyRate_sSup` in [AbramovFinitePartition](../Agafonov/Kamae1973/AbramovFinitePartition.lean). The entropy-zero clause `cappedGap_limit_entropy_zero` in [CappedGapZeroEntropy](../Agafonov/Kamae1973/CappedGapZeroEntropy.lean) is formalized for capped gaps. |
| Lemma 4.3 and (4.9), normal preimages under selection | `surjectivity` in [Surjectivity](../Agafonov/Kamae1973/Surjectivity.lean) |
| (4.1), implication chain | `conditionTwo_of_conditionThree` and `conditionOne_of_conditionTwo` in [ConditionChain](../Agafonov/Kamae1973/ConditionChain.lean) |
| Theorem 4, the four-condition characterization | `theorem4` in [Theorem4](../Agafonov/Kamae1973/Theorem4.lean), `theorem4Compact` in [CompactTheoremFour](../Agafonov/Kamae1973/CompactTheoremFour.lean) |
| Lemmas 5.1–5.2, conjunction and insertion/restriction | `completelyDeterministic_pointwiseAnd` in [SectionFiveAndClosure](../Agafonov/Kamae1973/SectionFiveAndClosure.lean), `writeAlong_restrictAlong` in [SectionFiveIndicatorAlgebra](../Agafonov/Kamae1973/SectionFiveIndicatorAlgebra.lean) |
| Theorems 5–6, composition and selection | `conditionFour_comp_iff` in [SectionFiveComposition](../Agafonov/Kamae1973/SectionFiveComposition.lean), `completelyDeterministic_selection` in [SectionFiveSelection](../Agafonov/Kamae1973/SectionFiveSelection.lean) |
| Corollaries 5–6 and Example 2 | `completelyDeterministic_writeAlong_iff` in [SectionFiveWriteAlongCorollary](../Agafonov/Kamae1973/SectionFiveWriteAlongCorollary.lean), `completelyDeterministic_restrictAlong` in [SectionFiveRestrictionCorollary](../Agafonov/Kamae1973/SectionFiveRestrictionCorollary.lean), `affineFloor_conditionFour` and `nestedAffineFloor_conditionFour` in [SectionFiveAffineComplexity](../Agafonov/Kamae1973/SectionFiveAffineComplexity.lean) and [SectionFiveNestedFloors](../Agafonov/Kamae1973/SectionFiveNestedFloors.lean) |

The compact metric theorem uses continuous finite-window tests for a non-point-mass Borel letter law and strictly increasing selections with linear growth. The induced entropy is expressed as a supremum over finite partitions. [Proof deviations](DEVIATIONS.md#normality-and-selection)

### Huang, Lutz, Mayordomo and Stull, Selection and Agafonov's theorem

Xiang Huang, Jack H. Lutz, Elvira Mayordomo, and Donald M. Stull, *Selection and Agafonov's theorem*, expository paper. [PDF](https://xianghuang.org/mypages/notes/files/afgonov.pdf).

| Result | Lean declaration and module |
|---|---|
| Section 2, Bernoulli measure, full support, simple normality, the sliding and blocking definitions | `LetterDistribution.wordMass` and `IsWeightedNormal` in [WeightedNormality](../Agafonov/WeightedNormality.lean), `LetterDistribution.bernoulli` in [WeightedOccupationAlmostSure](../Agafonov/WeightedOccupationAlmostSure.lean), `LetterDistribution.FullSupport` in [WeightedTransition](../Agafonov/WeightedTransition.lean), `IsSimplyWeightedNormal` in [PostnikovaContext](../Agafonov/PostnikovaContext.lean), `isWeightedNormal_iff_endingBlockFrequency` in [NivenSourceConventions](../Agafonov/NivenSourceConventions.lean), `IsWeightedBlockingNormal` in [NivenCounts](../Agafonov/NivenCounts.lean) |
| Theorem 2.1, Niven's equivalence for every letter law | `isWeightedNormal_iff_blocking` in [NivenEquivalence](../Agafonov/NivenEquivalence.lean) |
| Section 3, strategies and the transformations T and T⁻¹ | `historySelector` in [DoobSelection.Finite](../doob-selection/DoobSelection/Finite.lean), `selectedPreimage` in [DoobSelection.Theorem](../doob-selection/DoobSelection/Theorem.lean) |
| Theorem 3.1 (Doob), parts (a) and (b) and the completed measure | `measure_selectedPreimage_le`, `historyStrategy_measure_preserving`, `nullMeasurableSet_selectedPreimage` and `measure_selectedPreimage_le_null` in [DoobSelection.Theorem](../doob-selection/DoobSelection/Theorem.lean) |
| Selection rules τ_S and Observation 3.2, suffix-context strategies are generated by finite automata | `languageSelector` in [KamaeWeissTarget](../Agafonov/KamaeWeissTarget.lean), `suffixSelector` and `suffixSelector_select_prefix` in [PostnikovaSuffix](../Agafonov/PostnikovaSuffix.lean) |
| Theorem 3.3 (Postnikova), parts (a)–(c) | `weightedNormal_of_suffix_collective`, `postnikova_suffix_iff` and `postnikova_positive_suffix_iff` in [PostnikovaSuffix](../Agafonov/PostnikovaSuffix.lean) |
| Example 3.4, full support is needed in Theorem 3.3(b) | `HLMSSupportExample.postnikova_forward_counterexample` and `HLMSSupportExample.postnikova_forward_arbitrary_support_false` in [FullSupportCounterexamples](../Agafonov/FullSupportCounterexamples.lean) |
| Corollary 3.5, a collective relative to the strategies generated by finite automata is normal | `weightedNormal_of_suffix_collective`, applied to the finite automata `suffixSelector`, in [PostnikovaSuffix](../Agafonov/PostnikovaSuffix.lean) |
| Theorem 4.1, ergodic theorem for finite irreducible chains | `FiniteMarkov.exists_stationary`, `FiniteMarkov.IsStationary.pos`, `FiniteMarkov.IsStationary.unique`, `FiniteMarkov.cesaro_zero_tendsto` and `FiniteMarkov.cesaro_one_tendsto` in [FiniteStationary](../Agafonov/FiniteStationary.lean) |
| Strong connectivity and the chain of an automaton, (4.1) and (4.2) | `Selector.Reaches` in [RecurrentComponent](../Agafonov/RecurrentComponent.lean), `Selector.transitionMatrix` and `Selector.transitionMatrix_pow` in [WeightedTransition](../Agafonov/WeightedTransition.lean) |
| Proposition 4.2, strong connectivity and irreducibility | `Selector.transitionMatrix_isIrreducible_iff` in [WeightedTransition](../Agafonov/WeightedTransition.lean) |
| Theorem 4.3, almost-sure occupation frequencies | `Selector.exists_ae_occupation_frequencies` in [WeightedOccupationAlmostSure](../Agafonov/WeightedOccupationAlmostSure.lean) |
| Lemma 4.4, the main lemma: state–letter frequencies on every normal input | `Selector.exists_normal_stateLetter_frequencies` in [WeightedStateFrequencies](../Agafonov/WeightedStateFrequencies.lean) |
| Theorem 5.1 (Agafonov), parts (a) and (b) | `weightedNormal_of_suffix_collective` in [PostnikovaSuffix](../Agafonov/PostnikovaSuffix.lean); `Selector.simplyWeightedNormal_output` and `Selector.exists_weighted_selection_frequencies` in [WeightedSelectionDensity](../Agafonov/WeightedSelectionDensity.lean), `Selector.weightedNormal_reaches_closedState`, `Selector.reachableSelector_stronglyConnected` and `Selector.InfiniteOutput.reachable_tail` in [WeightedRecurrent](../Agafonov/WeightedRecurrent.lean) |
| Corollary 5.2, finite-state selection preserves normality | `weighted_agafonov` in [WeightedAgafonov](../Agafonov/WeightedAgafonov.lean), `Selector.comp` and `Selector.select_comp` in [Selector](../Agafonov/Selector.lean), and for the uniform law `agafonov` in [AgafonovTheorem](../Agafonov/AgafonovTheorem.lean) |
| Example 5.3, full support is needed in Theorem 5.1(b) and Corollary 5.2 | `HLMSSupportExample.agafonov_counterexample`, `HLMSSupportExample.alternating_not_simply` and `HLMSSupportExample.arbitrary_support_agafonov_false` in [FullSupportCounterexamples](../Agafonov/FullSupportCounterexamples.lean) |
| Section 6, the equivalence ≡_S and finitely many selected residual classes | `RightEquivalent` and `FiniteSelectedResiduals` in [KamaeWeissTarget](../Agafonov/KamaeWeissTarget.lean) |
| Proposition 6.1, finitely many selected residual classes and countable automata | `HLMSCountableExample.finiteSelectedResiduals_iff` and `HLMSCountableExample.finiteSelectedResiduals_of_accepting` in [CountableStateSelection](../Agafonov/CountableStateSelection.lean), with the residual-class automaton `residualSelector` of [ResidualClasses](../Agafonov/ResidualClasses.lean) |
| Theorem 6.2, a countable-state selector with one accepting state that does not preserve normality | `HLMSCountableExample.countable_selector_counterexample` and `HLMSCountableExample.sel_selectedResiduals` in [CountableStateSelection](../Agafonov/CountableStateSelection.lean); sparse changes keep normality by `isWeightedNormal_of_sparse_difference` in [FullSupportCounterexamples](../Agafonov/FullSupportCounterexamples.lean) |
| Theorem 6.3 (Kamae and Weiss) | `kamae_weiss_uniform` and, for the binary alphabet, `kamae_weiss` in [KamaeWeissTheorem](../Agafonov/KamaeWeissTheorem.lean), with `ProperOutput` in [KamaeWeissTarget](../Agafonov/KamaeWeissTarget.lean) |
| Section 7, finite-state gamblers, wagers and capital | `WeightedGambler`, `WeightedGambler.capital` and `WeightedGambler.RationalWagers` in [WeightedGambler](../Agafonov/WeightedGambler.lean) |
| Theorem 7.1 (Schnorr and Stimm, weighted form), parts (a) and (b) and the characterization | `WeightedGambler.schnorr_stimm_dichotomy` in [WeightedGamblerRate](../Agafonov/WeightedGamblerRate.lean), `exists_rational_weighted_exponential_gain` and `weighted_schnorr_stimm_iff` in [WeightedSchnorrStimm](../Agafonov/WeightedSchnorrStimm.lean) |
| Section 8, the counts N(B_k, X_n) and N_s(B_k, X_n) and Borel's definition | `blockCount` in [Target](../Agafonov/Target.lean), `residueBlockCount` and `IsWeightedBorelNormal` in [NivenCounts](../Agafonov/NivenCounts.lean), `finiteResidueCount` in [WeightedProduct](../Agafonov/WeightedProduct.lean) |
| Observation 8.1, Borel's definition implies the sliding and blocking definitions | `sum_residueBlockCount`, `IsWeightedBorelNormal.isWeightedNormal` and `IsWeightedBorelNormal.isWeightedBlockingNormal` in [NivenCounts](../Agafonov/NivenCounts.lean) |
| Lemma 8.2, the second-moment bound | `LetterDistribution.variance_finiteResidueCount` and `LetterDistribution.all_phase_bad_mass_le` in [WeightedProduct](../Agafonov/WeightedProduct.lean) |
| Lemma 8.3, a common exceptional set for all phases | `LetterDistribution.hlms_lemma_7_9_all_phases`, `LetterDistribution.hlms_lemma_7_9` and `LetterDistribution.all_length_bad_mass_le` in [NivenAllLengths](../Agafonov/NivenAllLengths.lean) |
| Lemma 8.4, limits from lower limits and the limit of the sum | `finite_frequency_tendsto_of_asymptotic_lower` in [NivenFrequency](../Agafonov/NivenFrequency.lean) |
| Theorems 8.5–8.6, the sliding definition implies Borel's, the blocking definition implies the sliding one | `IsWeightedNormal.isWeightedBorelNormal` and `isWeightedNormal_iff_borel` in [NivenEquivalence](../Agafonov/NivenEquivalence.lean), `IsWeightedBlockingNormal.isWeightedNormal` in [NivenBlocking](../Agafonov/NivenBlocking.lean) |
| Theorem 8.7, almost every sequence is normal | `LetterDistribution.measure_isWeightedNormal`, `LetterDistribution.measurableSet_isWeightedNormal`, `LetterDistribution.ae_isWeightedNormal`, `LetterDistribution.measure_stepBlockCount_deviation_le`, `LetterDistribution.ae_isWeightedBlockingNormal` and `LetterDistribution.exists_isWeightedNormal` in [WeightedNormalAlmostSure](../Agafonov/WeightedNormalAlmostSure.lean) |
| (8.11) and Lemmas 8.8–8.10, binomial point bounds | `HLMSBinomialTail.pmass`, `HLMSBinomialTail.sum_wordMass_count_eq`, `HLMSBinomialTail.one_sub_lt_exp_neg`, `HLMSBinomialTail.pmass_upper_lt` and `HLMSBinomialTail.pmass_lower_lt` in [BinomialTail](../Agafonov/BinomialTail.lean) |
| Lemmas 8.11–8.12, deviation bounds | `HLMSBinomialTail.bernoulli_window_deviation_le` and `HLMSBinomialTail.bernoulli_deviation_le` in [BinomialTailBernoulli](../Agafonov/BinomialTailBernoulli.lean), `HLMSBinomialTail.measure_window_deviation_le` and `HLMSBinomialTail.measure_deviation_le` in [BinomialTail](../Agafonov/BinomialTail.lean) |
| Theorem 8.13, the strong law of large numbers | `HLMSBinomialTail.bernoulli_ae_tendsto_count_div` in [BinomialTailBernoulli](../Agafonov/BinomialTailBernoulli.lean), `HLMSBinomialTail.ae_tendsto_count_div` in [BinomialTail](../Agafonov/BinomialTail.lean) |
| Simple normality almost everywhere for every letter law, after Theorem 8.13 | `LetterDistribution.ae_simple_frequency` in [WeightedNormalAlmostSure](../Agafonov/WeightedNormalAlmostSure.lean) |
| Appendix A, the law of a Markov chain on a countable state space | `Markov.pathMeasure`, `Markov.isMarkovChain_pathMeasure` and `Markov.IsMarkovChain.map_eq_pathMeasure` in [CountableMarkov.PathMeasure](../Agafonov/CountableMarkov/PathMeasure.lean) |
| Appendix A, first passage times, return probabilities, mean return times, recurrence and irreducibility | `Markov.TransMatrix.firstPassage`, `Markov.TransMatrix.returnProb`, `Markov.TransMatrix.meanReturn`, `Markov.TransMatrix.IsRecurrent`, `Markov.TransMatrix.IsPositiveRecurrent` and `Markov.TransMatrix.Irreducible` in [CountableMarkov.Basic](../Agafonov/CountableMarkov/Basic.lean), `Markov.IsMarkovChain.isRecurrent_iff_measure_frequently` in [CountableMarkov.Recurrence](../Agafonov/CountableMarkov/Recurrence.lean), `Markov.IsMarkovChain.lintegral_returnTime` and `Markov.TransMatrix.irreducible_iff_forall_chain` in [CountableMarkov.Excursion](../Agafonov/CountableMarkov/Excursion.lean) |
| Proposition A.1, the recurrence criterion and the class property | `Markov.TransMatrix.isRecurrent_iff_tsum_step` in [CountableMarkov.Recurrence](../Agafonov/CountableMarkov/Recurrence.lean), `Markov.TransMatrix.isRecurrent_of_irreducible` and `Markov.IsMarkovChain.measure_frequently_of_irreducible` in [CountableMarkov.Excursion](../Agafonov/CountableMarkov/Excursion.lean) |
| Theorem A.2, the ergodic theorem `V_j(n)/n → 1/m_j` | `Markov.IsMarkovChain.ae_tendsto_visits_div` in [CountableMarkov.Ergodic](../Agafonov/CountableMarkov/Ergodic.lean) |
| Theorem A.3, Cesàro limits and positive recurrence | `Markov.TransMatrix.tendsto_cesaro_step` and `Markov.TransMatrix.tsum_invMeanReturn_le_one` in [CountableMarkov.Cesaro](../Agafonov/CountableMarkov/Cesaro.lean), `Markov.TransMatrix.tsum_invMeanReturn_mul`, `Markov.TransMatrix.isPositiveRecurrent_of_irreducible`, `Markov.TransMatrix.tsum_invMeanReturn_eq_one`, `Markov.TransMatrix.invMeanReturn_eq_zero_of_not_isPositiveRecurrent` and `Markov.TransMatrix.tsum_invMeanReturn_eq_one_iff` in [CountableMarkov.Stationary](../Agafonov/CountableMarkov/Stationary.lean) |
| Example A.4, the simple random walk is recurrent with all Cesàro limits zero | `Markov.srw_irreducible`, `Markov.srw_step_two_mul`, `Markov.inv_le_srw_step_two_mul` and `Markov.srw_meanReturn_eq` in [CountableMarkov.RandomWalk](../Agafonov/CountableMarkov/RandomWalk.lean), `Markov.srw_isRecurrent`, `Markov.srw_invMeanReturn_eq_zero`, `Markov.srw_not_isPositiveRecurrent` and `Markov.srw_recurrent_cesaro_eq_zero` in [CountableMarkov.RandomWalkRecurrence](../Agafonov/CountableMarkov/RandomWalkRecurrence.lean) |

Theorem 3.3(b), Proposition 4.2, Theorem 4.3, Lemma 4.4, Theorem 5.1, Corollary 5.2 and Theorem 7.1 assume a full-support letter law; Examples 3.4 and 5.3 show that this hypothesis is needed in Theorem 3.3(b), Theorem 5.1(b) and Corollary 5.2. Theorem 3.1 holds for every probability measure on a measurable alphabet. Theorem 6.2 is stated, as in the paper, with finitely many selected residual classes: `HLMSCountableExample.sel_selectedResiduals` proves that the selection language of the automaton `HLMSCountableExample.sel` has finitely many selected residual classes. Lemmas 8.11 and 8.12 and Theorem 8.13 are stated, as in the paper, for a letter `b` with `0 < α(b) < 1`, and hold for every measure with the Bernoulli prefix law (`HLMSBinomialTail.HasPrefixLaw` in [BinomialTail](../Agafonov/BinomialTail.lean)); the declarations whose names begin with `bernoulli_` specialize them to the product measure through `HLMSBinomialTail.hasPrefixLaw_bernoulli` in [BinomialTailBernoulli](../Agafonov/BinomialTailBernoulli.lean). Lemma 8.3 is proved, as in the paper, through the second-moment bound of Lemma 8.2, for all phases at once. [Proof deviations](DEVIATIONS.md#normality-and-selection)

Supporting sources include Joseph L. Doob, *Note on Probability*, Annals of Mathematics 37(2), 363–367 (1936), for Theorem 3.1 [DOI](https://doi.org/10.2307/1968449). L. P. Postnikova, *On the Connection between the Concepts of Collectives of Mises–Church and Normal Bernoulli Sequences of Symbols*, Theory of Probability and Its Applications 6(2), 211–213 (1961), supplies the suffix-context criterion of Theorem 3.3 [DOI](https://doi.org/10.1137/1106028). Ivan Niven, *Irrational Numbers*, Mathematical Association of America (1956), [DOI](https://doi.org/10.5948/9781614440116), and Ivan Niven and H. S. Zuckerman, *On the Definition of Normal Numbers*, Pacific Journal of Mathematics 1(1), 103–109 (1951), [DOI](https://doi.org/10.2140/pjm.1951.1.103), supply the comparison of the normality conventions in Section 8.

## Finite-state dimension, divergence and strong dichotomy

### Dai, Lathrop, Lutz and Mayordomo, *Finite-state dimension*

Jack J. Dai, James I. Lathrop, Jack H. Lutz, and Elvira Mayordomo. “Finite-state dimension.” *Theoretical Computer Science* 310(1–3), 1–33 (2004). [Journal article](https://doi.org/10.1016/S0304-3975(03)00244-5)

The declarations are in `Agafonov.FSD`.

| Result | Lean declaration | Module | Scope |
|---|---|---|---|
| 3.1 | `prefixKraft_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | On a finite prefix-free family, the sum of discounted capitals is bounded by capital at the root. |
| 3.2 | `expensiveExtensions_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | Count the extensions whose capital exceeds a specified multiple of the mean. |
| 3.3 | `extensionBound_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | Bound the maximum capital growth on an extension. |
| 3.4 | `rescaleGale_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | Rescale an s-gale and preserve success when the exponent increases. |
| 3.5 | `lastBitExample_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Compute capital along the input 110 for the last-bit gambler. |
| 3.6 | `oppositeBetsExample_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Compute the one- and two-bit capital values of the opposite-bet accounts. |
| 3.7 | `addAccounts_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Add the capitals of two gamblers using product states and disjoint accounts. |
| 3.8 | `exponentOrder_holds` | [SetDimension](../Agafonov/FSD/SetDimension.lean) | Order the successful exponents. Exclusion of exponent zero requires a nonempty class. |
| 3.9 | `dimensionOrder_holds` | [SetDimension](../Agafonov/FSD/SetDimension.lean) | Compare gale Hausdorff dimension and finite-state dimension and establish monotonicity. |
| 3.10 | `unionDimension_holds` | [SetDimension](../Agafonov/FSD/SetDimension.lean) | Take the maximum of the dimensions on a binary union. |
| 3.11 | `positiveApproximation_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Approximate one account by strictly positive rational wagers with arbitrary exponential slack. |
| 4.1 | `linearCombination_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Close finite-state gales under finite nonnegative rational combinations. |
| 4.2 | `finiteRatios_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | The right-child-to-parent ratios of a one-account martingale at positive-capital parents form a finite set. |
| 4.3 | `oppositeBetsSeparation_holds` | [AccountSeparation](../Agafonov/FSD/AccountSeparation.lean) | The capital function of Example 3.6 requires more than one account. |
| 4.4 | `sumSeparation_holds` | [AccountSeparation](../Agafonov/FSD/AccountSeparation.lean) | At every nonnegative exponent, two one-account gales can have a sum that requires more than one account. |
| 4.5 | `accountSimulation_holds` | [AccountSimulation](../Agafonov/FSD/AccountSimulation.lean) | One account simulates success at every exponent in the unit interval with positive slack. The block length is clamped to at least one. |
| 4.6 | `oneAccountDimension_holds` | [AccountSimulation](../Agafonov/FSD/AccountSimulation.lean) | Restricting to one account preserves every class dimension. |
| 5.1 | `rationalDimensionLaws_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | Bound relative dimension, order it by inclusion of the rational parts, and compute it on a binary union. |
| 5.2 | `fixedPeriodDimension_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | A class with a specified positive eventual period has ordinary and relative dimension zero. |
| 5.3 | `boundedPeriodDimension_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | A class with bounded positive eventual periods has ordinary and relative dimension zero. |
| 5.4 | `finiteRationalPartDimension_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | A finite intersection with the ultimately periodic sequences gives relative dimension zero. |
| 5.5 | `rationalFrequencyDimension_holds` | [FrequencyTheorems](../Agafonov/FSD/FrequencyTheorems.lean) | A class of streams with a prescribed rational limiting one-frequency has ordinary and relative dimension equal to binary entropy. |
| 5.6 | `upperFrequencyDimension_holds` | [FrequencyTheorems](../Agafonov/FSD/FrequencyTheorems.lean) | A class with limsup one-frequency bounded by a real number in [0, 1/2] has both dimensions equal to the binary entropy of that bound. |
| 5.7 | `rationalSequencesDimension_holds` | [FrequencyDimension](../Agafonov/FSD/FrequencyDimension.lean) | The class of all ultimately periodic binary sequences has ordinary and relative dimension one. |
| 6.1 | `normalCapitalDichotomy_holds` | [NormalCapital](../Agafonov/FSD/NormalCapital.lean) | On a normal binary stream, one-account capital is eventually constant or decays exponentially. |
| 6.2 | `rationalDimensionACZero_holds` | [SpectrumTheorems](../Agafonov/FSD/SpectrumTheorems.lean) | Every rational in [0, 1] is realized as the dimension of a logspace-uniform AC⁰ sequence. The proof constructs the sequence and its circuits directly. |
| 6.3 | `normalACZero_holds` | [SpectrumTheorems](../Agafonov/FSD/SpectrumTheorems.lean) | A normal binary sequence exists in logspace-uniform AC⁰. |
| 6.4 | `dilutionSlots_holds` | [DilutionSlots](../Agafonov/FSD/DilutionSlots.lean) | In each block, rational dilution copies the input bits into the specified positions and fills the rest with zeros. |
| 6.5 | `dilutionDimension_holds` | [Dilution](../Agafonov/FSD/Dilution.lean) | Rational dilution multiplies singleton dimension by the dilution rate. |
| 7.1 | `zeroRunExample_holds` | [CompressionRecords](../Agafonov/FSD/CompressionRecords.lean) | Verify the four-state zero-run compressor and its sample output record. |
| 7.2 | `compressionCharacterization_holds` | [CompressionCharacterization](../Agafonov/FSD/CompressionCharacterization.lean) | Singleton finite-state dimension equals the finite-state compression ratio. |
| 7.3 | `compressorGamblerConstruction_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Construct the single-account block gambler from a compressor. |
| 7.4 | `compressorGamblerPartialBlock_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Compute its capital on a prefix ending inside a block. |
| 7.5 | `compressorGamblerBlocks_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Compute its capital at complete block boundaries. |
| 7.6 | `compressorGamblerAligned_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Prove the aligned capital lower bound with the journal penalty, using a count of output records. |
| 7.7 | `compressorGamblerBound_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Extend the capital lower bound to all input words with the journal's penalty. |
| 7.8 | `gamblerCompressorConstruction_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Construct an information-lossless block compressor from a nonvanishing, unit-capital one-account gambler. |
| 7.9 | `gamblerCompressorAligned_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Bound its output length on complete blocks. |
| 7.10 | `gamblerCompressorBound_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Extend the output-length bound to every input word. |

For 6.2–6.3, logspace uniformity means that the direct-connection language is decidable in deterministic logspace. The capital bounds in 7.6–7.7 use the journal's logarithmic penalty.

[Errata](ERRATA.md#dai-lathrop-lutz-and-mayordomo-2004) · [Proof deviations](DEVIATIONS.md#dai-lathrop-lutz-and-mayordomo)

### Bourke, Hitchcock and Vinodchandran, *Entropy rates and finite-state dimension*

Chris Bourke, John M. Hitchcock, and N. V. Vinodchandran. “Entropy rates and finite-state dimension.” *Theoretical Computer Science* 349(3), 392–406 (2005). [Journal article](https://doi.org/10.1016/j.tcs.2005.09.040)

The declarations in `Agafonov.FSD.BHV` give the compression and block-entropy characterizations of §5, prefix invariance, upper box dimension by language covers, finite-state genericity, and the applications to normal sequences and the ultimately periodic class.

| Result | Lean declaration | Module | Scope |
|---|---|---|---|
| 2.1 | `prefixInvariance_holds` | [BHVPrefixInvariance](../Agafonov/FSD/BHVPrefixInvariance.lean) | Ordinary and strong singleton dimensions are invariant under adding or removing finite prefixes. |
| 3.1 | `boxDimensionCover_holds` | [BHVLanguageEntropy](../Agafonov/FSD/BHVLanguageEntropy.lean) | Upper box dimension equals the entropy obtained from all-prefix covers by arbitrary languages. |
| 4.1 | `genericAvoidsNowhereDense_holds` | [BHVLanguageEntropy](../Agafonov/FSD/BHVLanguageEntropy.lean) | Finite-state genericity is equivalent to avoiding every finite-state nowhere-dense set. |
| 5.1 | `dimensionCompression_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary singleton dimension equals the infimum of lower compression ratios. |
| 5.2 | `strongDimensionZivLempel_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Strong singleton dimension equals the Ziv–Lempel ratio with pointwise compressor optimization at each prefix. |
| 5.3 | `zivLempelBlockEntropy_holds` | [BHVUniformBlockCode](../Agafonov/FSD/BHVUniformBlockCode.lean) | The Ziv–Lempel ratio equals the aligned upper block-entropy rate. |
| 5.4 | `strongDimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Strong singleton dimension equals the aligned upper block-entropy rate. |
| 5.5 | `classDimensionCompression_holds` | [BHVClassCompression](../Agafonov/FSD/BHVClassCompression.lean) | Ordinary and strong class dimensions equal the infima of worst-case lower and upper compression ratios, respectively. Each compressor serves the whole class. |
| 5.6 | `uniformBlockCompressor_holds` | [BHVUniformBlockCode](../Agafonov/FSD/BHVUniformBlockCode.lean) | For each positive block length, one lossless compressor attains both entropy-rate bounds on every sequence, with overhead at most two divided by the block length. |
| 5.7 | `compressorBlockEntropyBound_holds` | [BHVCompressorEntropy](../Agafonov/FSD/BHVCompressorEntropy.lean) | Lower and upper compression ratios bound the corresponding aligned block-entropy rates up to a vanishing term for each fixed compressor. |
| 5.8 | `blockEntropyMultiples_holds` | [BHVBlockEntropy](../Agafonov/FSD/BHVBlockEntropy.lean) | Replacing a positive block length by a positive integer multiple can leave each entropy rate unchanged or reduce it. The finite proof groups aligned blocks on the same prefix. |
| 5.9 | `classDimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary and strong class dimensions equal the infima over block lengths of the corresponding worst-case aligned block-entropy rates. |
| 5.10 | `dimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary singleton dimension equals the aligned lower block-entropy rate. |
| 6.1 | `normalDimension_holds` | [BHVApplications](../Agafonov/FSD/BHVApplications.lean) | A binary sequence is normal exactly when its ordinary finite-state dimension is one. |
| 6.2 | `periodicClassDimension_holds` | [BHVApplications](../Agafonov/FSD/BHVApplications.lean) | The class of all ultimately periodic binary sequences has ordinary finite-state dimension one. |

The log-loss comparison `logLossDimension_holds` identifies ordinary dimension with Dai, Lathrop, Lutz and Mayordomo's gale dimension for arbitrary binary sequence classes. For singleton sequences, `uniformStrongDimension_holds` identifies strong log-loss dimension with rational-wager strong gale dimension under the uniform binary law. Both are in [BHVLogLossTransport](../Agafonov/FSD/BHVLogLossTransport.lean). The finite aligned grouping lemma behind 5.8 is `blockEntropyGrouping_holds` in [BHVBlockEntropy](../Agafonov/FSD/BHVBlockEntropy.lean).

[Errata](ERRATA.md#bourke-hitchcock-and-vinodchandran-2005) · [Proof deviations](DEVIATIONS.md#bourke-hitchcock-and-vinodchandran)

### Huang, Lutz, Mayordomo and Stull (2021)

Xiang Huang, Jack H. Lutz, Elvira Mayordomo, and Donald M. Stull, *Asymptotic Divergences and Strong Dichotomy*, IEEE Transactions on Information Theory 67(10), 6296–6305 (2021). [DOI](https://doi.org/10.1109/TIT.2021.3085425).

| Result | Lean declaration and module |
|---|---|
| II.1(1)–(2) and II.2(1)–(2), zero upper divergence and normality on supported inputs | `ADSD_normalAt_iff_upperBlockDivergence_eq_zero_of_supported` in [ADSDDivergenceAtLength](../Agafonov/ADSDDivergenceAtLength.lean), `ADSD_isWeightedNormal_iff_upperDivergence_eq_zero_of_supported` in [ADSDSupportedDivergenceZero](../Agafonov/ADSDSupportedDivergenceZero.lean) |
| II.1(3)–(4) and II.2(3)–(4), comparison with other normal streams | `ADSD_relativeComparator_iff_normalAt` and `ADSD_relativeComparator_iff_weightedNormal` in [ADSDRelativeComparatorIff](../Agafonov/ADSDRelativeComparatorIff.lean), `ADSD_relative_universal_zero_iff_supported_normal_at` and `ADSD_relative_universal_zero_iff_supported_normal` in [ADSDSupportedComparator](../Agafonov/ADSDSupportedComparator.lean) |
| III.1(1), exponential wins from upper divergence | `ADSDSourceGamma_upperWinner` in [ADSDSourceGamma](../Agafonov/ADSDSourceGamma.lean) |
| III.1(2), corrected risk dichotomies | `positive_risk_dichotomy` in [PositiveRiskDichotomy](../Agafonov/PositiveRiskDichotomy.lean), `reset_risk_dichotomy` in [ResetRiskDichotomy](../Agafonov/ResetRiskDichotomy.lean) |
| IV.1, dimension baseline with support and alternative infimum conventions | `ADSD_finiteState_dimension_chain_supported` in [ADSDSupportedDimensionBaseline](../Agafonov/ADSDSupportedDimensionBaseline.lean), `finiteStateCappedDimension_chain` in [ADSDCappedDimension](../Agafonov/ADSDCappedDimension.lean), `extendedFiniteStateDimension_chain` in [ADSDExtendedDimensionChain](../Agafonov/ADSDExtendedDimensionChain.lean) |
| Lemma V.1, lower divergence and infinitely-often exponential gain | `ADSDSourceGamma_lowerWinner` in [ADSDSourceGamma](../Agafonov/ADSDSourceGamma.lean) |
| V.2, dimension bound for a positive denominator | `ADSD_entropyDimension_of_positive_denominator` in [ADSDPositiveGammaDimension](../Agafonov/ADSDPositiveGammaDimension.lean) |
| Equations (19), (25), (32), (34), (35) | `blockLawGambler_capital_lower_bound` in [BlockLawGamblerPrefactor](../Agafonov/BlockLawGamblerPrefactor.lean), `ADSD_lowerDivergence_selection_eventually` in [ADSDLowerDivergenceSelection](../Agafonov/ADSDLowerDivergenceSelection.lean), `ADSD_sameIndex_blockLaw_gale_exponential` in [ADSDSameIndexGaleCriterion](../Agafonov/ADSDSameIndexGaleCriterion.lean), `ADSD_eqThirtyFive_fraction_le` in [ADSDEq35Fraction](../Agafonov/ADSDEq35Fraction.lean) |

[Errata](ERRATA.md#huang-lutz-mayordomo-and-stull-2021) · [Proof deviations](DEVIATIONS.md#huang-lutz-mayordomo-and-stull)

## Normal numbers in the sense of Wall

### Wall (1949)

Donald Dines Wall, *Normal Numbers*, Ph.D. thesis, University of California, Berkeley (1949). [Berkeley thesis catalogue](https://math.berkeley.edu/publications?order=field_openberkeley_pubs_type&page=17&pubtype=All).

| Result | Lean declaration and module |
|---|---|
| §1, uniform distribution and canonical radix digits | `wallUD_iff_intervalUD`, `wallDigit_eq_floor_difference`, and `wallWord_iff_cylinder` in [WallDistributionAndDigits](../Agafonov/Wall1949/WallDistributionAndDigits.lean) |
| Theorem 1, Class II and digit normality | `wallClassII_iff_isNormal` in [WallClassTwo](../Agafonov/Wall1949/WallClassTwo.lean) |
| Theorem 2, shifted simple normality and Class III | `wallClassIII_iff_shifted_classI` in [WallClassThree](../Agafonov/Wall1949/WallClassThree.lean) |
| Theorem 3, full measure for Class V over a countable base family | `wallClassV_ae` in [WallClassFiveMetric](../Agafonov/Wall1949/WallClassFiveMetric.lean) |
| Theorem 4 and two corollaries, interval and residue prescription and emptiness of Class VI | `wall_positive_prescribed_intervals_infinite` and `wall_classVI_empty` in [WallPrescribedIntervals](../Agafonov/Wall1949/WallPrescribedIntervals.lean), `wall_floor_residue_prescription_infinite` in [WallFloorResidues](../Agafonov/Wall1949/WallFloorResidues.lean) |
| Theorem 5 and its corollary, division in Class II | `wallClassII_div` and `wallClassII_div_two_pow` in [WallClassTwoDivision](../Agafonov/Wall1949/WallClassTwoDivision.lean) |
| Theorem 6, division in Class III | `wallClassIII_div` in [WallClassThreeDivision](../Agafonov/Wall1949/WallClassThreeDivision.lean) |
| Corollaries 2–3, floor-residue tests and Class IV closure | `wallClassIII_iff_floorResidueFrequency`, `wallClassIV_iff_floorResidueFrequency`, and `wallClassIV_rat_affine` in [WallFloorResidueCriterion](../Agafonov/Wall1949/WallFloorResidueCriterion.lean) |
| Theorem 7, extracting digits at regularly spaced positions | `wallTheoremSeven` in [WallTheoremSeven](../Agafonov/Wall1949/WallTheoremSeven.lean) |
| Theorem 8, density along powers | `wallDensePowers` in [WallDensePowers](../Agafonov/Wall1949/WallDensePowers.lean) |
| Theorem 9 and §5, greedy residue permutation and concatenation | `wallGreedy_theoremNine` in [WallGreedyCycle](../Agafonov/Wall1949/WallGreedyCycle.lean), `wallConcatStream_classII` in [WallDeBruijnGrowth](../Agafonov/Wall1949/WallDeBruijnGrowth.lean) |
| Class V integer translation | `wall_classV_add_integer_of_asymptotically_integral` in [WallTranslationMetric](../Agafonov/Wall1949/WallTranslationMetric.lean), `classV_integer_translation_counterexample` in [WallOVAddCounterexample](../Agafonov/Wall1949/WallOVAddCounterexample.lean) |
| Theorem 9 corollary and §5 lexicographic extremality | `wallGreedy_last` in [WallGreedyCycle](../Agafonov/Wall1949/WallGreedyCycle.lean), `wallGreedy_lexGreatest` and `wallGreedy_complement_lexLeast` in [WallGreedyLexGreatest](../Agafonov/Wall1949/WallGreedyLexGreatest.lean) |
| Weyl criterion and van der Corput bound | `wallUD_iff_weyl` in [WallFourierConverse](../Agafonov/Wall1949/WallFourierConverse.lean), `wall_vanDerCorput_limit` in [WallVanDerCorput](../Agafonov/Wall1949/WallVanDerCorput.lean) |

[Errata](ERRATA.md#wall-1949) · [Proof deviations](DEVIATIONS.md#wall)

## Normality by automata and random matrix products

### Bienvenu, Cifuentes and Gimbert (2026)

Laurent Bienvenu, Santiago Cifuentes, and Hugo Gimbert, *Characterizing Normality via Automata and Random Matrix Products*, arXiv:2604.12457v1 (2026). [Preprint](https://arxiv.org/abs/2604.12457v1).

Theorems 7 and 8 give exponential convergence of matrix mass and expected capital along normal inputs. Corollary 9 characterizes normality by bounded expected capital for every probabilistic betting automaton. Theorem 36 classifies strongly connected superfair matrix families from exact algebraic input by a deterministic exponential-space machine. [Errata](ERRATA.md#bienvenu-cifuentes-and-gimbert-2026) · [Proof deviations](DEVIATIONS.md#random-matrix-products)

| Result | Lean declaration and module |
|---|---|
| Claim 1 | `caseOne_claimOne_finiteWord_of_universalRisk` in [CaseOneClaimOne](../Agafonov/MatrixNormality/CaseOneClaimOne.lean) |
| Claim 2 | `caseOne_claimTwo_concentration` in [CaseOneClaimTwo](../Agafonov/MatrixNormality/CaseOneClaimTwo.lean) |
| Claim 3 | `caseOne_claimThree` in [CaseOneConclusion](../Agafonov/MatrixNormality/CaseOneConclusion.lean) |
| Claim 4 | `caseOne_all_rows_of_basis` in [CaseOneEndpoint](../Agafonov/MatrixNormality/CaseOneEndpoint.lean) |
| Claim 5 | `caseTwo_claimFive_rate` in [CaseTwoClaimFiveRate](../Agafonov/MatrixNormality/CaseTwoClaimFiveRate.lean) |
| Claim 6 | `caseTwo_claimSix_eventual` in [CaseTwoConclusion](../Agafonov/MatrixNormality/CaseTwoConclusion.lean) |
| Claim 7 | `caseTwo_claimNine_probability_of_basis` in [CaseTwoClaimFive](../Agafonov/MatrixNormality/CaseTwoClaimFive.lean) |
| Claim 8 | `caseTwo_claimEight_basisToAll` in [CaseTwoPackedWindows](../Agafonov/MatrixNormality/CaseTwoPackedWindows.lean) |
| Claim 9 | `caseTwo_claimNine_of_basis` in [CaseTwoPackedWindows](../Agafonov/MatrixNormality/CaseTwoPackedWindows.lean) |
| Claim 10 | `claimTen_liveContraction` in [ComponentLiveInduction](../Agafonov/MatrixNormality/ComponentLiveInduction.lean) |
| Theorem 5 and Corollary 9 | `probabilisticBettingAutomata_iff_normal_univ` in [PBATransport](../Agafonov/MatrixNormality/PBATransport.lean) |
| Definition 6 | `FairRows` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean), `SuperfairRows` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean) |
| Definition 10 | `HilbertDist` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Definition 18 | `wordRisk` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Definition 19 | `riskCompensator` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Definition 31 | `rowLive` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean) |
| Equation (12) | `wordSupermartingale_maximal` in [UniformWordConcentration](../Agafonov/MatrixNormality/UniformWordConcentration.lean) |
| Lemma 11 | `hilbert_lone_le` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Lemma 12 | `hilbert_vecMul_nonexpansive` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Lemma 17 | `logCapital_supermartingale` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Lemma 20 | `compensatedCapital_supermartingale` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Lemma 21 | `finiteMarkov_occupation_ae` in [FiniteMarkovOccupation](../Agafonov/FiniteMarkovOccupation.lean) |
| Lemma 23 | `Selector.exists_closed_word_of_finite` in [SupportAutomaton](../Agafonov/MatrixNormality/SupportAutomaton.lean) |
| Lemma 24 | `riskCont_risk_continuity` in [RiskContinuity](../Agafonov/MatrixNormality/RiskContinuity.lean) |
| Lemma 25 | `lemma25_bottom_component_witness` in [T36PolynomialConditions](../Agafonov/MatrixNormality/T36PolynomialConditions.lean) |
| Lemma 35 | `positiveEigenrowPolynomialFormula_exists_unique` in [T36PolynomialConditions](../Agafonov/MatrixNormality/T36PolynomialConditions.lean), `positiveEigenrowSystem_spectral_bound` in [T36PolynomialConditions](../Agafonov/MatrixNormality/T36PolynomialConditions.lean) |
| Proposition 16 | `propositionSixteen_absorbing` in [ExtendedWordConcentration](../Agafonov/MatrixNormality/ExtendedWordConcentration.lean) |
| Proposition 22 | `futureBlock_occupation_ae` in [FutureBlockOccupation](../Agafonov/MatrixNormality/FutureBlockOccupation.lean) |
| Proposition 26 | `pseudoMixes_contraction` in [ProjectiveMixing](../Agafonov/MatrixNormality/ProjectiveMixing.lean) |
| Proposition 27 | `pseudoMixes_geometric_convergence` in [ProjectiveConvergence](../Agafonov/MatrixNormality/ProjectiveConvergence.lean) |
| Proposition 28 | `caseZero_eventually_zero` in [SupportAutomaton](../Agafonov/MatrixNormality/SupportAutomaton.lean) |
| Proposition 29 | `caseOne_conclusion` in [CaseOneConclusion](../Agafonov/MatrixNormality/CaseOneConclusion.lean) |
| Proposition 30 | `caseTwo_claimNine_conclusion` in [CaseTwoConclusion](../Agafonov/MatrixNormality/CaseTwoConclusion.lean), `caseTwo_positive_limit_of_nonextinct` in [CaseTwoPositiveLimit](../Agafonov/MatrixNormality/CaseTwoPositiveLimit.lean) |
| Proposition 32 | `rowLive_homogeneous` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean), `rowLive_subadditive` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean), `rowLive_letter_increment` in [StableCapitalGrowth](../Agafonov/MatrixNormality/StableCapitalGrowth.lean) |
| Proposition 33 | `stronglyConnected_liveContraction` in [StronglyConnectedCapital](../Agafonov/MatrixNormality/StronglyConnectedCapital.lean) |
| Proposition 34 | `fairRows_of_star_stableRow` in [StarNonfairExclusion](../Agafonov/MatrixNormality/StarNonfairExclusion.lean) |
| Theorem 1 | `finiteStateMartingale_normality_iff` in [FiniteStateMartingaleNormality](../Agafonov/MatrixNormality/FiniteStateMartingaleNormality.lean) |
| Theorem 7 | `normalMatrix_mass_exponential_convergence` in [NormalMatrixConvergence](../Agafonov/MatrixNormality/NormalMatrixConvergence.lean) |
| Theorem 8 | `pba_expectedCapital_exponential_convergence` in [ProbabilisticCapitalConvergence](../Agafonov/MatrixNormality/ProbabilisticCapitalConvergence.lean) |
| Theorem 13 | `positive_rectangular_contraction` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Theorem 14 | `wordSupermartingale_maximal_allHorizons` in [WordSupermartingaleMaximal](../Agafonov/MatrixNormality/WordSupermartingaleMaximal.lean) |
| Theorem 15 | `wordSupermartingale_azuma` in [UniformWordConcentration](../Agafonov/MatrixNormality/UniformWordConcentration.lean) |
| Theorem 36, exact classification for algebraic inputs | `t36ExactFlags_correct` in [T36StationaryExact](../Agafonov/MatrixNormality/T36StationaryExact.lean) |
| Theorem 36, bounded reduction | `t36BoundedReduction` in [BoundedReduction.lean](../Agafonov/MatrixNormality/Classifier/BoundedReduction.lean); `t36EncodedReduction` in [StationaryEncoding.lean](../Agafonov/MatrixNormality/ClassifierQueries/StationaryEncoding.lean); `classifierQuerySize` in [ClassifierQuerySize.lean](../Agafonov/MatrixNormality/ClassifierQueries/ClassifierQuerySize.lean). A binary existential-real query and a Boolean support scan determine all case flags. The query payload has polynomial length in the certified input length, and the two support layers have exponential total length. |
| Theorem 36, deterministic exponential-space machine | `Agafonov.MatrixNormality.ClassifierQueries.T36MachineEXPSPACE_holds` in [MachineClassifier](../Agafonov/MatrixNormality/ClassifierMachine/MachineClassifier.lean). One fixed deterministic bit machine halts on every bit string of length $n$ and uses at most $2^{p(n)}$ work cells for a fixed polynomial $p$. Its terminal state gives all three flags on certified algebraic-input encodings. |
| Figure 2 examples | `t36CaseZeroExample_caseZero` in [T36Examples](../Agafonov/MatrixNormality/T36Examples.lean), `t36Example_simultaneousCases` in [T36Examples](../Agafonov/MatrixNormality/T36Examples.lean) |

## Multi-head finite-state dimension

### Huang, Li, Lutz and Lutz (2026)

Xiang Huang, Xiaoyuan Li, Jack H. Lutz, and Neil Lutz, *Multi-Head Finite-State Dimension*, arXiv:2509.22912v2 (2026). [Preprint](https://arxiv.org/abs/2509.22912v2).

| Result | Lean declaration and module | Lean statement |
|---|---|---|
| Definition 3.1 and Observation 3.2 | `MultiheadGambler` in [MultiheadGambler](../Agafonov/MultiheadGambler.lean), `trailingHeadSpeed` in [MultiheadPositionalSpeed](../Agafonov/MultiheadPositionalSpeed.lean) | Gambler model and rational limiting speeds for trailing heads. |
| Definitions 4.1–4.7 | `finiteCapital` in [MultiheadFiniteWord](../Agafonov/MultiheadFiniteWord.lean), `gale`, `Success`, and `StrongSuccess` in [MultiheadGales](../Agafonov/MultiheadGales.lean), `dimH`, `DimH`, `dimMH`, and `DimMH` in [MultiheadPredimension](../Agafonov/MultiheadPredimension.lean) | Finite-word capital, gales, ordinary and strong success, fixed-head dimensions, and the infimum over positive head counts. |
| Definitions 5.2–5.3 | `Schedule` in [MultiheadRepairedMachine](../Agafonov/MultiheadRepairedMachine.lean), `transformSubset` and `transformSubset_zero` in [MultiheadSequenceMap](../Agafonov/MultiheadSequenceMap.lean) | Prime schedule and parity transformation with the source bit at index zero. |
| Lemma 5.4 | `repairedStream_upper` and `hierarchyStream_upper` in [MultiheadHierarchyUpper](../Agafonov/MultiheadHierarchyUpper.lean) | Dimension upper bounds using the corrected phase and parity machine. |
| Lemmas 5.5 and 5.8 | `boundedMissingDirection` in [MultiheadHierarchyDirectionAssembly](../Agafonov/MultiheadHierarchyDirectionAssembly.lean), `backwardPartitionBound` in [MultiheadHierarchyChaining](../Agafonov/MultiheadHierarchyChaining.lean) | A direction missed by a gambler's heads beyond a fixed scale, and a backward partition bound for capital. |
| Theorem 5.1 | `multihead_hierarchy_theorem` in [MultiheadHierarchyTheorem](../Agafonov/MultiheadHierarchyTheorem.lean) | For every positive head count, some binary sequence has both dimensions strictly smaller when one head is added. |
| Theorem 6.1 | `multihead_instability_theorem` and `multihead_union_instability` in [MultiheadInstability](../Agafonov/MultiheadInstability.lean) | For each $h\ge2$, two binary sequences from a common source each have ordinary and strong $h$-head dimension at most $1-1/p_{h+1}$, with $p_{h+1}$ the $(h+1)$st prime. Their two-element union has both $h$-head dimensions one. |
| Theorem 7.1 | `union_success_shift` in [MultiheadUnionSuccess](../Agafonov/MultiheadUnionSuccess.lean) | One combined machine preserves ordinary and strong success with an arbitrarily small positive exponent shift. |
| Corollary 7.2 | `dimMH_union` and `DimMH_union` in [MultiheadUnionPredimension](../Agafonov/MultiheadUnionPredimension.lean) | For alphabets of size at least two, both dimensions are stable under finite unions after taking the infimum over head counts. |

At one head, the dimensions agree with ordinary and strong finite-state dimension for alphabets of size at least two. See `dimH_one_eq_finiteStateDimension` and `DimH_one_eq_finiteStateStrongDimension` in [MultiheadPredimension](../Agafonov/MultiheadPredimension.lean).

[Errata](ERRATA.md#huang-li-lutz-and-lutz-2026) · [Proof deviations](DEVIATIONS.md#multi-head-dimension)

## Finite-state independence and normality by transducers

### Becher, Carton and Heiber (2018)

Verónica Becher, Olivier Carton, and Pablo Ariel Heiber. “Finite-State Independence.” *Theory of Computing Systems* 62(7), 1555–1572, 2018. The table uses the numbering of the arXiv preprint. [DOI](https://doi.org/10.1007/s00224-017-9821-6), [arXiv v2](https://arxiv.org/abs/1611.03921v2)

The compression and measure results use a common alphabet of size at least two. Unless linked otherwise, modules are in [Agafonov/Becher](../Agafonov/Becher).

| Preprint item | Lean declaration and module | Scope |
|---|---|---|
| Definition 2.1 | `blockCount`, `IsNormal`, [`Agafonov/Target.lean`](../Agafonov/Target.lean) | Sliding occurrence counts and normality. Windows that cross the right edge of a prefix give a bounded difference from the paper’s contained count. |
| Definition 3.1 | `Transducer`, `Compressor`, `rho`, `rhoCond`, `Transducer.lean` | One-to-one compression and conditional compression ratios. |
| Proposition 3.2 | `conditional_zero`, `Bch32OracleCode.lean` | A stream produced by a transducer from its oracle has conditional ratio zero given that oracle. |
| Proposition 3.3 | `frequency_defect`, `Bch33ConditionalCode.lean` | Distinct limiting frequencies of two paired symbols with the same oracle symbol imply conditional ratio strictly below one. |
| Definition 3.4 | `FSIndependent`, `Transducer.lean` | Both conditional ratios equal their positive plain ratios. |
| Theorem 4.1 | `join_normal`, `Bch41JoinNormal.lean` | Interleaving two independent normal streams gives a normal stream. |
| Proposition 4.2 | `proposition_four_two`, `Bch42Proposition.lean` | A normal oracle and conditional ratio one imply a normal join. |
| Theorem 4.3 | `normal_join_not_independent`, `Bch43JoinWitness.lean` | Two explicitly binary normal streams can have a normal join and fail independence. |
| Theorem 4.4 | `exists_normal_even_self_similar`, `EvenSelfSimilarNormal.lean` | Existence of a normal binary stream that equals its even subsequence. The proof assigns independent fair bits to odd indices and uses their values at all indices with the same odd part. |
| Theorem 5.1 | `independentPairs`, `Bch5Theorems.lean` | Finite-state independent pairs have full product Bernoulli measure. |
| Lemma 5.2 | `oracle_block_bound_of_maximal`, `Bch53OracleRate.lean` | Block form: each aligned occurrence of a nonempty word of maximal forward cardinality in an accepted oracle prefix is charged to a distinct primary read. |
| Lemma 5.3 | `oracle_use_rate`, `Bch53OracleRate.lean` | For a fixed transducer and normal oracle, the bound on oracle reads relative to primary reads is uniform in the primary stream and all sufficiently long accepting prefixes. The theorem chooses its constants after fixing the oracle. |
| Theorem 5.4 | `oracleDoesNotHelp`, `Bch5Theorems.lean` | For each fixed normal oracle, the primary streams for which the oracle strictly improves compression form a null set. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

### Becher and Heiber (2013)

Verónica Becher and Pablo Ariel Heiber. “Normal numbers and finite automata.” *Theoretical Computer Science* 477, 109–116, 2013. [DOI](https://doi.org/10.1016/j.tcs.2013.01.019)

The characterization is stated for streams over a finite alphabet of size at least two. Modules are in [Agafonov/Becher](../Agafonov/Becher).

| Paper item | Lean declaration and module | Checked result |
|---|---|---|
| Characterization Theorem | `normalIncompressibleStatement_holds`, `nonnormalCompressibleStatement_holds`, `A2Plain.lean`; `normal_iff_incompressible`, `Bch41JoinNormal.lean` | Normality is equivalent to incompressibility by finite-state compressors. The lossless finite-record and productive stream compression ratios agree by `plainRatioCompatibilityStatement_holds` in `A2Plain.lean`. |
| Lemma 1 | `alphabetPowerStatement_holds`, `A2Compilers.lean` | Grouping letters into blocks of fixed positive length preserves the compression ratio with the appropriate alphabet units. |
| Lemma 2 | `restrictedSelectorDensityStatement_holds`, `A2SelectionProof.lean` | A selector with $k$ states and no cycle consisting entirely of nonselecting states selects at least a $1/k$ lower density on every input. |
| Lemma 3 | `twoOutputRatioStatement_holds`, `A2Compilers.lean` | Allowing two output tapes leaves the infimal compression ratio unchanged. |
| Agafonov's Theorem | `agafonovViaCompressionStatement_holds`, `selectorNormalCharacterizationStatement_holds`, `A2SelectionProof.lean` | A finite-state selector of a normal input has normal output when the output is infinite. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

### Álvarez, Becher and Carton (2019)

Nicolás Álvarez, Verónica Becher, and Olivier Carton. “Finite-state independence and normal sequences.” *Journal of Computer and System Sciences* 103, 1–17, 2019. [DOI](https://doi.org/10.1016/j.jcss.2019.02.001)

The independence characterization uses normal streams over alphabets each of size at least two. A complete copying driver has a transition for every symbol on its selected tape. The probability estimates concern its total copying emissions. Accepted shuffles require infinite reads on both tapes. Modules are in [Agafonov/Becher](../Agafonov/Becher).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Theorem 1 | `mixedAlphabetCharacterizationStatement_holds`, `A3MixedCharacterization.lean`; `theoremOneStatement_holds`, `A3TheoremOneHolds.lean` | For two normal streams whose alphabet sizes may differ and are both at least two, independence is equivalent to state fairness of every complete driver and to normality of every accepted oblivious selection in both orientations. Compression uses the logarithm of the output alphabet size divided by the logarithm of the primary alphabet size as its normalization factor. On a common alphabet the equivalence also covers normality of accepted shuffles and of total copying outputs. |
| Theorem 2 | `theoremTwoStatement_holds`, `A3TheoremTwoHolds.lean`; `computableIndependentPair_holds`, `A3AlphabetStatements.lean` | Computes an independent normal pair for each alphabet of size at least two and gives the corresponding existential computability theorem. |
| Theorem 2, one-letter case | `not_nonemptyAlphabetIndependentPair`, `A3UnaryException.lean` | The printed claim fails for one letter because the sole stream has plain ratio zero. |
| Definition 3 | `containedCount`, `alignedCount`, `A3Serial.lean`; `alignedNormalStatement_holds`, `A3Weights.lean` | Contained and aligned occurrence counts and a checked equivalence of aligned and sliding normality. |
| Definitions 4–5 | `rho`, `rhoCond`, `FSIndependent`, `Transducer.lean`; `commonSerialRatioStatement_holds`, `A3SerialRecode.lean`; `serialRhoCond`, `TypedIndependent`, `A3Serial.lean` | The serial and mask ratios agree on a common alphabet. The distinct-alphabet formulation measures compression in the primary alphabet's logarithmic units. |
| Lemma 6 | `lineWeightStatement_holds`, `positiveAlphabetLineWeight_holds`, `A3Line.lean` | The componentwise weight formula uses weight zero at the fresh initial state. The first theorem assumes alphabet sizes at least two. The companion works for all nonempty alphabets. |
| Lemma 7 | `partialEdgeFairRecurrenceStatement_holds`, `A3PartialRecurrence.lean`; `balancedClosedClassStatement_holds`, `A3Balance.lean` | Every infinite defined run of a deterministic table eventually stays in a closed strongly connected component if the enabled edges from each state have equal limiting frequencies. For complete drivers over alphabets of size at least two, edge fairness also gives state fairness. |
| Proposition 8 | `stateEdgeFairStatement_holds`, `positiveAlphabetStateEdgeFair_holds`, `A3LineFair.lean` | State fairness and edge fairness are equivalent for complete drivers over nonempty alphabets, independently of normality. The companion includes one-letter alphabets. |
| Lemma 9 | `lookaheadConnectivityStatement_holds`, `A3Lookahead.lean` | For complete strongly connected drivers with positive buffer lengths and alphabet sizes at least two, the full-buffer graph is strongly connected when both tapes are active. An inactive buffer indexes the closed components otherwise. |
| Lemma 10 | `lookaheadWeightStatement_holds`, `A3LookaheadWeight.lean` | The componentwise weight denominator uses the product of the buffer factors for the active tapes. |
| Definitions 11–12 | `IsSelector`, `IsObliviousSelector`, `IsShuffler`, `A3Serial.lean` | Selector, oblivious selector, and shuffler predicates. |
| Lemma 13 | `finiteInverseTraceStatement_holds`, `A3Weights.lean`; `inverseTrace_unique`, `A3Statements.lean` | A complete driver over a common alphabet of size at least two gives exactly one trace from each start state for every finite output word. Determinism gives at most one trace for any transition table in the model. |
| Proposition 14 | `propositionFourteenStatement_holds`, `A3PropositionFourteen.lean` | Given independent normal streams on a common alphabet of size at least two, an infinite oblivious selection from the second stream is normal and independent of the first. |
| Definition 15 | `goodEvent`, `goodSet`, `A3Construction.lean` | Finite-prefix frequency tests for emissions of complete copying drivers. |
| Lemma 16 | `fixedPatternConcentrationStatement_holds`, `A3Concentration.lean` | For each fixed nonempty pattern the additive tails include the endpoints of the strict good test. The proof gives the printed bound and a sharper one without the factor $a^{2r-2}$, with the printed floor and tolerance range. |
| Proposition 17 | `singleMachineGoodMassStatement_holds`, `A3Emission.lean` | The stated constants and strict good-event probability bound apply to total copying emissions. |
| Proposition 18 | `finiteGoodMassStatement_holds`, `A3Thresholds.lean` | The strict joint good-event probability bound holds for the first $t$ complete drivers in the enumeration, with events defined on total copying emissions. |
| Proposition 19 | `analyticThresholdStatement_holds`, `A3Thresholds.lean` | With floored pattern lengths and $n\ge a^{96}$, both concentration inequalities give the mass bound $1-1/n^2$. |
| Definition 20 | `analyticIntersection`, `allRationalGood`, `A3Construction.lean` | The analytic intersection starts at stage one, with all pairs allowed at stage zero. The implemented sequence uses rational tests. |
| Lemma 21 | `goodHorizonNormal_holds`, `A3PropositionFourteen.lean` | Good total emissions along increasing horizons with bounded consecutive ratio, diverging driver and pattern cutoffs, and vanishing tolerance give both normal marginals, independence and normality of every total emission. The geometric horizons fit these hypotheses without a mass estimate at the initial horizon. |
| Algorithm 5.22 | `greedyConstructionStatement_holds`, `A3TheoremTwoHolds.lean`; `ComputedDigitsStatement_holds`, `A3Computable.lean` | The executable construction uses exact rational tests, an explicit initial horizon, and the least maximizing child. |
| Proposition 23 | `propositionTwentyThreeStatement_holds`, `A3TheoremTwo.lean` | Double-exponential bounds on `exhaustiveChargedWork` for $n$ total output letters under any fixed polynomial inspection charge. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

## Algorithmic thermodynamics of gamblers and selection

### Pushdown dimension is at least half of finite-state dimension

Binary tapes, rational betting masses, and early and late pushdown snapshot conventions. The dimension comparisons distinguish bounded and unbounded storage and ordinary and strong success.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem 3.1 | `finiteWordEntropy_holds`, [FiniteWordEntropyAssembly.lean](../Agafonov/Algthermo/FiniteWordEntropyAssembly.lean) | Aligned block entropy is bounded by twice the read cost per block plus logarithmic block-width overhead, for positive word mass. |
| Lemma 3.3 | `linearTime`, [PushdownSilentClock.lean](../Agafonov/Algthermo/PushdownSilentClock.lean) | For each gambler, the snapshot clock is at most a constant times (input length plus one) on defined words. |
| Theorem 4.1 | `halfBarrier_holds`, [PushdownHalfBarrier.lean](../Agafonov/Algthermo/PushdownHalfBarrier.lean) | Finite-state dimension is at most twice pushdown dimension, for both timing conventions, both storage classes and ordinary and strong success. The extended-dimension version covers arbitrary classes of pushdown masses. |
| Corollary 4.2 | `wordwiseComparison_holds`, [WordwiseComparison.lean](../Agafonov/Algthermo/Pushdown/WordwiseComparison.lean) | For each pushdown gambler and positive η, one finite-state mass bounds the squared pushdown mass times the factor $2^{-c-η\lvert w\rvert}$ for some nonnegative c, uniformly over words. |
| Proposition 4.3 | `boundedInclusion`, [PushdownBoundedInclusion.lean](../Agafonov/Algthermo/PushdownBoundedInclusion.lean) | Unbounded-class dimension is no greater than bounded-class dimension, for both timings and success notions. |
| Corollary 4.4 | `rationalOptimality_holds`, [RationalPaddingDimension.lean](../Agafonov/Algthermo/Pushdown/RationalPaddingDimension.lean) | Every rational d strictly between zero and one is realized by a tape with ordinary finite-state dimension d and ordinary pushdown dimension d/2 for both timing and boundedness choices. |
| Theorem 5.2 | `compressorEntropy_holds`, [CompressorEntropyLimits.lean](../Agafonov/Algthermo/CompressorEntropyLimits.lean) | Lossless pushdown compressors return the output and final control state; twice the lower and upper compression rates bound ordinary and strong finite-state dimension respectively. |
| Theorem 6.1, Lemmas 6.2–6.3 | `normalMirror_holds`, [MirrorUpperAssembly.lean](../Agafonov/Algthermo/MirrorUpperAssembly.lean) | Normal inputs have ordinary pushdown dimension at least one half; the explicit normal mirror tape attains one half with either timing and boundedness choice. |
| Theorem 6.4 | `strongNormalMirror_holds`, [MirrorUpperAssembly.lean](../Agafonov/Algthermo/MirrorUpperAssembly.lean) | The cut-mirror tape is normal and attains one half for ordinary and strong pushdown dimension in both storage and timing choices. |
| Proposition 7.4 | `twoCounterPrediction_holds`, [CounterPredictor.lean](../Agafonov/Algthermo/StorageGibbs/CounterPredictor.lean) | Every computable binary tape has a total unbounded two-counter predictor assigning mass one to every prefix; the best universal lower-bound coefficient is zero. |
| Theorem 7.6 | `queueTwoStack_holds`, [QueueTwoStack.lean](../Agafonov/Algthermo/StorageGibbs/QueueTwoStack.lean) | Explicit normal queue and two-stack tapes admit sublinear-cost gamblers, with dimension and strong dimension zero and sharp universal coefficient zero. |
| Theorem 7.9 | `visibleOptimality_holds`, [VisibleOptimalityAssembly.lean](../Agafonov/AlgthermoLeaves/VisibleOptimalityAssembly.lean) | A tape of finite-state dimension 1/3 has visible pushdown dimension 1/6. The best coefficient is 1/2 for the binary action and for the union over visible actions. |
| Theorem 8.2 | `pushdownSelection_holds`, [SelectionPushdown.lean](../Agafonov/Algthermo/Pushdown/SelectionPushdown.lean) | For a defined pushdown selection of positive lower density δ, the ordinary finite-state dimension of the output is bounded below by (pushdown dimension of input − (1−δ))/δ; normal input gives the bound 1−1/(2δ). |
| Theorem 8.3 | `contextFreeSelection_holds`, [ContextFreeSelection.lean](../Agafonov/Algthermo/Pushdown/ContextFreeSelection.lean) | A real-time deterministic pushdown selector specified by a context-free accepted-prefix language selects a positive-density output from a normal binary tape with lower zero-frequency at least 9/16. |
| Proposition 9.2 | `equalityCost_holds`, [EqualityCost.lean](../Agafonov/Algthermo/Pushdown/EqualityCost.lean) | At positive equality d/2 in the half-barrier inequality, a single gambler has arbitrarily long aligned positive-mass prefixes at every sufficiently large block width, with near-optimal read cost, small excess over push cost, and segment entropy near dk/2. |

### Partition functions of finite-state energies and the loss of normality

Complete real-weighted automata with every state initial and final, and the free-start pinning energy.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Positive and negative side theorems (§§3–4) | `MatrixPressureTransitions_holds`, [PressureTransitions.lean](../Agafonov/Algthermo/Energy/PressureTransitions.lean) | Classifies positive normal-temperature intervals, uniqueness below their endpoint, coexistence at a finite positive endpoint and the negative-temperature wordwise criterion for sum-product energies. |
| Tropical energies (§5) | `TropicalPressureTransitions_holds`, [PressureTransitions.lean](../Agafonov/Algthermo/Energy/PressureTransitions.lean) | The same classification for max-plus run energies. |
| Channel variance criterion (§4) | `ChannelVarianceCriterion_holds`, [ChannelVariance.lean](../Agafonov/Algthermo/Energy/ChannelVariance.lean) | There is a return marker; for every such marker and either aggregation, sublinear active-channel variance is equivalent to the uniform-mean wordwise lower bound on energy. |
| Equilibrium sequences of the pinning energy (§6) | `PinningEquilibrium_holds`, [PinningEquilibrium.lean](../Agafonov/Algthermo/Energy/PinningEquilibrium.lean) | For positive pinning weight ε, at inverse temperatures β ≤ 1/ε the uniform equilibrium is unique and equilibrium sequences are exactly normal. Above the threshold the equilibrium sequences exist with ordinary and strong dimension P(β)−βP′(β)<1, tending to one at the threshold from above. |

### Adaptive three-head gamblers: predimension one does not imply randomness

Adaptive head motion depends on the observed letters; head counts include the leading head.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem 2.1 | `ThreeHeadSeparation_holds`, [ThreeHeadSeparation.lean](../Agafonov/Algthermo/Heads/ThreeHeadSeparation.lean) | There is a binary tape of dimension one at every positive head count on which an adaptive three-head gambler strongly succeeds with monotone normalized capital and logarithmic growth exponent 1/2 relative to log n. |

### Kamae–Weiss for infinite-order affine normality

Point selection by a strictly increasing enumeration; its linear-growth condition expresses positive lower density. Affine normality measures the number of distinct slopes, allowing multiple offsets per slope.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem I | `AffineEntropy_holds`, [EntropyTheorems.lean](../Agafonov/Algthermo/Affine/EntropyTheorems.lean) | For finite-alphabet tapes, affine orthogonality is equivalent to vanishing affine-past conditional entropy. |
| Theorem A, Proposition B0 and Corollaries B1–B2 | `TruncatedEntropy_holds`, [EntropyTheorems.lean](../Agafonov/Algthermo/Affine/EntropyTheorems.lean) | The identity-window entropy equals affine-past entropy; any finite affine family has truncated entropy bounded by the sum of its slopes times that entropy. Vanishing for every family is equivalent to affine orthogonality. |
| Theorem II | `EntropicBias_holds`, [EntropicBias.lean](../Agafonov/Algthermo/Affine/EntropicBias.lean) | If the mask has positive past entropy η, for every alphabet size b ≥ 2 there is a jointly affine-normal input of every order with a selected letter upper frequency at least 1/b+η²/(16b). |
| Theorem IV | `NormalOutput_holds`, [NormalSelection.lean](../Agafonov/Algthermo/Affine/NormalSelection.lean) | For positive-lower-density selectors, ordinary normal output for every infinite-order affine-normal input over every alphabet of size at least two is equivalent to zero mask past entropy. |
| Theorem III | `InfiniteOrderSelection_holds`, [SelectionTheorems.lean](../Agafonov/Algthermo/Affine/SelectionTheorems.lean) | Preservation of infinite-order affine normality is equivalent to comparable selection ranks and zero mask past entropy, for positive-lower-density enumerations. |
| Corollary V(b) | `InfiniteOrderSqueeze_holds`, [SelectionTheorems.lean](../Agafonov/Algthermo/Affine/SelectionTheorems.lean) | For such enumerations and infinite-order input, preservation of any fixed output order h ≥ 2 is equivalent to infinite-order preservation. |

### Kamae–Weiss for finite affine orders

Point selectors on every finite alphabet of size at least two; positive lower density except where positive natural density is specified.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem 1 | `FiniteOrderSelection_holds`, [FiniteAndMixedSelection.lean](../Agafonov/Algthermo/Order/FiniteAndMixedSelection.lean) | At every finite order h ≥ 2, preservation is equivalent to complete determinism of the mask and comparable ranks. |
| Theorem 2 | `OrderSeparation_holds`, [OrderSeparation.lean](../Agafonov/Algthermo/Order/OrderSeparation.lean) | There are completely deterministic masks with noncomparable ranks, and infinite-order preserving masks that fail to preserve ordinary normality from every positive finite input order. |
| Theorem 3 | `NullKernelSelection_holds`, [NullKernelCharacterization.lean](../Agafonov/Algthermo/Order/NullKernelCharacterization.lean) | At every positive finite or infinite input order, ordinary normal-output preservation is equivalent to absence of a bounded affine null kernel correlated with a finite mask window. |
| Theorem 4 | `MultiplicativeSelection_holds`, [MultiplicativeSelection.lean](../Agafonov/Algthermo/Order/MultiplicativeSelection.lean) | For a normal completely multiplicative binary sign (encoded additively modulo two), the paired enumeration preserves infinite-order normality and admits a nonnormal selected output from every positive finite input order on every alphabet of size at least two. |
| Theorem 5(b) | `MixedSelection_holds`, [FiniteAndMixedSelection.lean](../Agafonov/Algthermo/Order/FiniteAndMixedSelection.lean) | For positive natural density and 3 ≤ h ≤ j ≤ 2h−2, preservation from input order j to output order h is equivalent to complete determinism and comparable ranks. |

### Selection-based multi-head Kamae–Weiss

Binary finite-state selectors acting on observed streams, with dimension and success for adaptive multi-head gamblers.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem E and Corollary E1 (§§2.3–2.4, 3.7) | `FlaggedSelection_holds`, [FlaggedSelection.lean](../Agafonov/Algthermo/Heads/FlaggedSelection.lean) | A tape normal in dimension at every head count has flagged output of density 1/4, ordinary normality and adaptive dimension 1/2 at every head count at least two. |
| Theorem K (§2.7) | `HeadProductSharpness_holds`, [HeadProductSharpness.lean](../Agafonov/Algthermo/Heads/HeadProductSharpness.lean) | For positive g,r with gr ≥ 2, a clocked g-head selector retains one symbol in every block of length 2^(g−1), on every input, yet sends some tape of (gr−1)-head dimension one to output of r-head dimension below one. |
| Cycle criterion (§2.5) | `SelectorCycle_holds`, [SelectorCycle.lean](../Agafonov/Algthermo/Heads/SelectorCycle.lean) | For a one-head selector, cycle balance is equivalent to same-order dimension-normality preservation at every positive head count, all-head to two-head preservation, and bounded discrepancy on positive-density normal inputs; balance also preserves adaptive randomness. |
| Witness theorem (§2.11) | `SelectionWitness_holds`, [SelectionWitness.lean](../Agafonov/Algthermo/Heads/SelectionWitness.lean) | A positive-density, unbounded-discrepancy selection on a two-head dimension-normal tape admits a witness with any prescribed finite input prefix, all-head dimension normality, the same movement case, and positive-density output of two-head dimension below one. |
| Semantic characterization (§2.11) | `SemanticSelection_holds`, [SemanticSelection.lean](../Agafonov/Algthermo/Heads/SemanticSelection.lean) | For adaptive two-head selectors, all-head to two-head dimension-normality preservation is equivalent to bounded discrepancy on positive-density inputs from either all-head or two-head dimension-normal classes, to preservation from order 2r to r at every positive r, and to all-head preservation. |

### Restricted blind-feedback separator

Blind movement is determined by a fixed finite record window with source-letter coordinates erased from the movement record.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Separation theorem | `BlindSeparator_holds`, [BlindSeparator.lean](../Agafonov/Algthermo/Heads/BlindSeparator.lean) | For each rational 0<η≤1/4, a normal binary tape is blind-locally normal yet has adaptive two-head dimension below one; a toggle gambler has exponential gain and positive asymptotic correlation along an increasing subsequence. |

### Finite-state likelihood ratios along Gibbs-generic sequences: convergence and a sharpness example

Hölder Gibbs probability laws and cylinder-generic sequences over finite alphabets of size at least two.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Generic suppression | `genericSuppression_holds`, [GibbsSuppression.lean](../Agafonov/Algthermo/StorageGibbs/GibbsSuppression.lean) | For nonnegative substochastic emission matrices, concentration on sets of asymptotically full Gibbs mass with exponentially small emission mass implies eventual exponential suppression of the prefix likelihood ratio on every cylinder-generic sequence. |
| Likelihood convergence | `gibbsLikelihoodConvergence_holds`, [GibbsConvergence.lean](../Agafonov/Algthermo/StorageGibbs/GibbsConvergence.lean) | For each finite hidden Markov presentation the ratio of its prefix mass to the Gibbs cylinder probability converges to a finite nonnegative limit and is bounded. |
| Parity-phase sharpness | `parityLikelihoodSharpness_holds`, [ParityLikelihoodSharpness.lean](../Agafonov/Algthermo/ParityLikelihoodSharpness.lean) | A stationary, mixing, fully supported binary parity source with unequal positive phase probabilities has no continuous reverse conditional. On a cylinder-generic tape the likelihood ratio from phase A has liminf zero and limsup equal to the reciprocal of the stationary mass of phase A. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)
