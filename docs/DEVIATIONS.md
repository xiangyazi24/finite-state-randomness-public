# Proof deviations

These tables describe alternative proofs and state the scope of their conclusions. See the [paper catalogue](PAPERS.md) for declarations and modules and [Errata](ERRATA.md) for source corrections.

## Normality and selection

| Item | Formal argument and scope | Verdict |
|---|---|---|
| Agafonov, selection theorem | The proof uses finite-chain occupation and frequencies of state/letter pairs on each normal input. The weighted version permits full-support Bernoulli laws on finite alphabets. | Equivalent for binary uniform normality. Better in alphabet and law scope. |
| Schnorr–Stimm, capital rates | The proof takes normalized logarithms and uses state/letter frequencies. It gives exponential loss in recurrent betting classes, positive eventual constant capital on surviving neutral classes, and treats ruin separately. The converse constructs a fixed rational gambler using a finite block law. | Equivalent qualitative conclusion, with corrected quantitative reasoning. |
| Kamae–Weiss, main theorem | The proof tracks the finite succession of accepting residual classes. It bounds discrepancy at selected output ranks by fair-block estimates and properness. The source uses a conditional-entropy argument. | Equivalent for the main theorem. |
| Kamae, Lemmas 3.1–3.2 | The positive-entropy joining is built by finite lookback approximation and coupling. The disjointness direction uses a finite replication inequality for zero-entropy block families. | Equivalent for the finite block families used in the development. |
| Kamae, Theorem 3 | A direct construction paints successive stages using correlated joining marginals and finite rounding. This supplies the failure of the collective condition without using the joining-realization theorems as an intermediate. | Equivalent conclusion with fewer proof dependencies. |
| Kamae, Lemmas 4.2–4.3 and (4.24) | The induced entropy calculation uses the supremum over finite capped return-gap partitions. The normal preimage construction uses capped gaps, finite entropy transfer, and independent random filling of skipped positions. | Equivalent entropy-rate identity in the finite-partition formulation. Restricted to capped gaps in the entropy-zero clause of Lemma 4.2. |
| Kamae, Theorem 4, compact metric alphabet | Finite partitions approximate continuous tests. Relative random filling lifts the binary selector characterization to the compact metric formulation. | Equivalent in the stated continuous-test formulation. |
| Selection and Agafonov's theorem, §7 | Finite moments and a common all-phase frequency observable give the needed normality equivalences and almost-sure statements. | Equivalent for the qualitative implications. |

## Finite-state dimension

### Dai, Lathrop, Lutz and Mayordomo

| Item | Formal argument and scope | Verdict |
|---|---|---|
| 3.1 | Prove the Kraft inequality for each finite prefix-free set. | Restricted to finite prefix-free sets. |
| 4.5 | The reset simulation controls every prefix. The terminal incomplete block costs up to one extra factor equal to the account count. One construction covers every positive account count. | Better all-prefix control, with a larger constant. Equivalent success implication. |
| 5.2 | Index patterns by absolute time modulo their period and start each clock immediately. Positive wagers absorb the finite transient. | Simpler construction using the clock alone. |
| 5.5 | The binomial mass at its integer mean gives a type-count bound for every positive length divisible by the rational denominator. Choosing favorable blocks state by state gives an eventually periodic witness and bounds capital at all prefixes. | Better finite estimate and direct witness construction. |
| 5.6 | A fixed rational wager at a nearby frequency bounds all streams in the upper-frequency class via cross entropy. The ambient bound handles the endpoint one half. | Equivalent. |
| 5.7 | Choose a least-favored bit at every state of the one-account witness. The resulting periodic tail gives the lower bound directly. | Direct proof using eventual periodicity. |
| 6.1 | Transport one-account capital to the nonnegative Schnorr–Stimm gambler and factor out the seed. Use a slightly larger decay base below one to obtain the strict bound. | Equivalent. Zero initial capital gives constant capital. |
| 6.2–6.3 | Use an explicit spectrum sequence and a uniform depth-two selector circuit. Count full rows and bound the incomplete row. At rate one, the counts give uniform sliding block frequencies. | Direct circuit and normal sequence construction. |
| 6.4 | Reduced numerator and denominator give the positions directly through quotient and remainder. | Equivalent. |
| 6.5 | The phase counters simulate all accounts simultaneously. A prefix rounds down to its last complete block with a fixed extension bound. | The simulation works directly with any positive number of accounts. |
| 7.6–7.7 | Count output-length fibers at each reachable starting state, using injectivity of the pair consisting of output and final state. The journal penalty applies, with a capital lower bound in 7.7. | Equivalent to the repaired journal argument. |
| 7.8 | Finite Kraft sufficiency supplies the prefix code of the requested lengths, with decoding from the reached state. | Better, with simpler code construction. |
| 7.9–7.10 | Induct by removing the first full input block. The return for the rest of the input starts at the reached state. An incomplete final block emits nothing. | Better, with a direct all-input estimate. |

### Bourke, Hitchcock and Vinodchandran

| Item | Formal argument and scope | Verdict |
|---|---|---|
| 2.1 | Add one deterministic initial step in one direction and restart at the state reached after it in the other. Then induct on the prefix length, with extended-real loss. | Equivalent. |
| 5.3 | An exact-state-count class contains a copier, and output length attains its minimum. A geometric comparison law bounds the entropy cost of the output length at a minimizing machine. | Better, allowing unbounded transition output lengths at each state count. |
| 5.5 | Use the DLLM compression constructions in both directions. Compare extended nonnegative log losses before the infima are converted to real values. | Equivalent, including zero-probability words. |
| 5.6 | Reset a positive rational Laplace predictor after each superblock. A Shannon code and finite buffer yield a lossless transducer and allow arbitrarily small overhead for each positive block length. | One code for the whole class, including prefixes ending inside a block. |
| 5.7 | Apply the same finite Gibbs bound to lower and upper rates. The output and final state determine the block from each reachable start. | Better, with one argument for both rates. |
| 5.8 | Compare pooled short blocks and a longer block made of an integer number of them on the same prefix. A product comparison law and Gibbs' inequality give the finite bound, and continuity aligns the limiting horizons. | Restricted to integer multiples, with an explicit bound on the difference between the sample horizons. |
| 5.9 | The uniform code works at each fixed positive block length, and the converse sends the fixed-compressor penalty to zero uniformly over the class. | Equivalent class equality by a direct uniform bound. |
| 6.1–6.2 | Transport log-loss dimension to the DLLM one-account dimension and apply the normality and ultimately periodic class theorems. | Equivalent. |

### Huang, Lutz, Mayordomo and Stull

| Item | Formal argument and scope | Verdict |
|---|---|---|
| III.1(1) and V.1 | Realize a full-support rational block law as a finite-state gambler. A positive prefix prefactor extends the aligned capital estimates to general prefixes. | Equivalent for the stated positive-rate conclusions, with a total logarithmic estimate. |
| III.1(2) | Use limiting joint occupation frequencies for positive wagers. Split zero and positive risk rates, and handle ruin separately. For surviving nonnegative wagers restart risk after the appropriate cutoff. | Restricted scope and corrected conclusions. |
| V.2 and (34) | Use one positive rational block law with entropy, divergence and log-gale inequalities on common aligned block horizons. Compare numerator and denominator after proving the necessary signs. | Restricted to a positive denominator. Better quantifier control. |

## Wall

| Item | Formal argument and scope | Verdict |
|---|---|---|
| Theorem 3 and Weyl's metric input | A second-moment bound for powers at a fixed real base and a countable union of null sets prove the countable-family theorem. | Equivalent for Class V, with no rounding of the intermediate index in the quoted metric criterion. |
| Theorem 4 | Build nested closed cores inside the prescribed open intervals. Distinct branches give infinitely many bases. | Better, with an interior-point guarantee. |
| Theorem 9 | For the greedy permutation, use closure of the visited prefix under both preimages of each visited even state. Prove the periodic digit correspondence with bounded residue representatives. | Equivalent theorem with repaired induction. |
| §5, concatenation of cycles | Control the order of each new cycle relative to the accumulated length. A uniform estimate for incomplete cycles gives normality, in particular for consecutive orders. | Restricted to increasing orders with the stated growth bound. |
| Class V integer translation | Integer or asymptotically integral powers allow the translation argument. A finite-product Fourier construction proves an actual counterexample in a family also containing a noninteger base. The proof uses a half-leading-derivative bound, sums the integer-difference exceptional sets by leading degree, and proves convergence of the finite products. | Translation theorem for asymptotically integral powers and a counterexample to unrestricted closure. |

## Random matrix products

| Item | Formal argument and scope | Verdict |
|---|---|---|
| Proposition 27 | After one pseudo-mixing step, use a compact positive subset of the simplex and a projective contraction. The geometric bound is uniform starting from that first step. | Equivalent attraction result with the corrected time range. |
| Proposition 30 and Claim 10 | Control the absolute size of successive norm changes by the betting part of the mass. A positive stable subrow proves the positive limit in the nonextinct case. Carry transferred mass through the intermediate component vector and include all four events in the induction. | Better, with a corrected estimate and explicit positivity. |
| Theorem 36 | Case 2 is equivalent to a stationary mass-stable row of mass one. From an exact algebraic input representation, rational polynomial arithmetic and division-free elimination at an isolated common root decide the finite tests. The classifier and its correctness are `t36ExactFlags` and `t36ExactFlags_correct` in [T36StationaryExact](../Agafonov/MatrixNormality/T36StationaryExact.lean). | Equivalent decision conclusion for exact algebraic inputs, with an executable classifier. |

## Multi-head dimension

| Item | Formal argument and scope | Verdict |
|---|---|---|
| Definition 5.3 and Lemma 5.4 | Use the initial source bit at index zero and recursive parity at positive multiples. A finite clock aligns each certain wager with the already-read parity information, yielding the corrected capital and the same dimension bound. | Equivalent intended bound, with a repaired machine. |
| Lemma 5.5 | From the rational slope intervals select a fixed direction and a starting scale before quantifying the block endpoint. A lag argument handles leader-speed heads. See `boundedMissingDirection` in [MultiheadHierarchyDirectionAssembly](../Agafonov/MultiheadHierarchyDirectionAssembly.lean). | Better, with an endpoint-independent direction and explicit handling of degenerate speeds. |
| Lemma 5.8 | Use an exact backward partition with floored endpoints. The estimate is bounded by a constant times the exponential with the chosen margin. See `backwardPartitionBound` in [MultiheadHierarchyChaining](../Agafonov/MultiheadHierarchyChaining.lean). | Better partition and exponent control. |
| Theorem 5.1 | A finite count bounds the probability of each assignment to the unobserved bits. A union bound controls gains after guessing those bits. One source eventually avoids the exceptional prefixes for each rational gambler and margin. | Equivalent existence result for each positive head count. |
| Theorem 6.1 | One shared fair-coin source eventually avoids summable exceptional prefixes for every rational gambler code and margin. A direction missed by the gambler identifies one of the two variants. Products of capital factors handle zero wagers. | Equivalent existence result with the quantitative bounds for each head count of at least two. |
| Theorem 7.1 and Appendix C | Round allocation on a finite mesh using a division-free comparison. Give zero total capital its own default. A multiplicative loss factor to the power of the prefix length is absorbed by the exponent shift. | Better, with a total update and both ordinary and strong success in one theorem. |

## Multi-head language hierarchies

| Item | Formal argument and scope | Verdict |
|---|---|---|
| Ďuriš–Královič–Pardubská, Theorem 12 and Lemmas 15–16 | Use a padded canonical schedule and guard its transient and periodic phases. In `theorem12_of_terminal_at_right`, one-way motion lets defined-time agreement extend to padded runs when every finite maximal source run ends with all heads at the right marker. `phaseCoordinateAdvance_holds` uses the certified one-based coordinate and sufficient tape room. [DefinedTimeCanonical.lean](../Agafonov/MultiheadLanguage/DefinedTimeCanonical.lean) | Three-head simulation for padded sources and for one-marker defined-time sources with the stated terminal condition. The Lemma 15 certificates permit constant phases. Lemma 16 uses certified coordinates. |
| Ďuriš–Královič–Pardubská, Theorem 17 | Extend the monotone schedule from the actual computations at unrealized times and count eligible nested pairs with a positive blank separator. | Equivalent class separation at defined times with the corrected witness. The lower bound also allows sensing. |
| Holzer, Theorem 6 | Compile head positions carried on numeric tracks to a one-work-tape logspace machine. In the other direction, compile a structured head program using base-(input length plus two) digit registers. | Equivalent class equalities for the stated logspace machine definition. |
| Holzer, Lemma 7 | Holzer states completeness under deterministic log-time reductions. `holzerLemmaSeven_holds` uses projections with logspace-computable symbol indices. A sequential output-address tape with arbitrary leading zeros also permits out-of-range queries that share a long prefix with a query for the first symbol. The time bound forces the same answer, so every reduction output must be empty in this formulation. [UniformIndexedArithmetic.lean](../Agafonov/Holzer/UniformIndexedArithmetic.lean) | Two-head membership and completeness under logspace-uniform projections. `holzerLogtimeLemmaSevenStatement_false` refutes completeness under the sequential arbitrary-address formulation. [LogtimeAccessibility.lean](../Agafonov/Holzer/LogtimeAccessibility.lean) |
| Holzer, Theorem 8 and Corollary 9 | Use indexed constant-width streams for the circuit-to-machine inclusion. A padded schedule gives agreement at jointly defined times, and ordinary deterministic two-way machines give the L upper bound. The logspace characterization then gives both forward implications of Corollary 9. [UniformDefinedTime.lean](../Agafonov/Holzer/UniformDefinedTime.lean) | Equality and both equivalences with padded or synchronized trajectories. At defined times, logspace-uniform NC¹ is contained in the head union, the head union is contained in L, and both forward implications hold. |
| Holzer, Theorem 10 | `HolzerTheoremTenStatement_holds` proves both inclusions through constant-width adjacent-layer branching programs. [CollapseConverse.lean](../Agafonov/Holzer/CollapseConverse.lean) | One-head collapse for each positive nonuniform head count, in all three trajectory conventions and for both determinism choices. |
| Holzer, Corollary 11, Lemma 12 and Lemma 14 | Use adjacent-layer branching programs for the width estimate and adjacency-matrix encodings for the one-head graph-accessibility result. | Restricted to adjacent-layer programs and the adjacency-matrix encoding, respectively. |
| Holzer, Corollary 11 and Lemma 12, shortest-distance width | `holzerPolySize_subset_dagWidth` inserts a path of repeated input queries before the original program. Paths with inconsistent answers assign graph distances to original vertices. Every computation reaches the original start. [DagDistanceWidth.lean](../Agafonov/Holzer/DagDistanceWidth.lean) | Width at most three at shortest-distance levels for an equivalent family, with polynomial depth and preservation of determinism. |
| Holzer, Theorem 13 and Corollaries 15–16 | Identify the polynomial-size DAG branching-program classes with literal L/poly and NL/poly by `holzerPolySize_eq_spaceAdvice`. Use uniform reductions and advice closure to derive the last implication in Corollary 16. | Equivalent for the directly stated advice-class conclusions, including the deterministic data-independent targets in Corollary 15. |
| Holzer, Theorem 17 and Corollary 18 | Replace Monien's cited argument by direct unary diagonalization against deterministic tables. A larger width cutoff accommodates a reverse-search totalizer whose final-state flip preserves the source nonfinal-blocking test. The register simulator produces the answer at every admitted length. | Equivalent for the deterministic hierarchy. |
| Holzer, Theorem 17(2), and Ďuriš–Královič–Pardubská, Theorem 2 | `holzerNondeterministicHierarchy_one` uses the nonregular unary power-of-two language, which has a two-head recognizer. [NondeterministicHierarchy.lean](../Agafonov/Holzer/NondeterministicHierarchy.lean) | Strict inclusion from one to two heads on every finite nonempty alphabet. |
| Holzer, Theorems 24 and 26, and Petersen, Theorem 1 and Corollary 1 | Recover the advice results through scheduled slots and branching programs. The advised hierarchy collapses to five heads with padding or synchronization. The nonuniform upper bound and the padded construction give the same equality at defined times, which also gives the defined-time Corollary 27. | Equivalent for the stated advice class equalities and collapse. |

## Transducers and finite-state independence

| Item | Formal argument and scope | Verdict |
|---|---|---|
| Becher–Carton–Heiber, Theorem 4.4 | Assign independent fair bits to the odd parts of positive indices. A window-variance bound proves almost-sure normality and supplies a normal word whose even subsequence is the word itself. | Equivalent existence result. |
| Becher–Heiber, Lemma 3 and Agafonov's theorem | Construct a total buffered two-output encoder and compare via actual selected-prefix lengths. | Equivalent conclusions with repaired endpoint and subsequence estimates. |
| Álvarez–Becher–Carton, Theorem 1 across alphabet sizes | `mixedAlphabetCharacterizationStatement_holds` conditions a fixed-step compression bound on a finite oracle preview. An injective record contains the endpoint, output and unread primary suffix. Averaging under the stationary state law gives the normalized compression bound. Positive output density transfers the subexponential bound on gambler capital from machine steps to selected-output length. [A3MixedCharacterization.lean](../Agafonov/Becher/A3MixedCharacterization.lean) | Independence, state fairness, and accepted oblivious selection normality are equivalent for normal streams over alphabet sizes at least two. |
| Álvarez–Becher–Carton, Lemma 7 | `partialEdgeFairRecurrenceStatement_holds` balances limiting incoming and outgoing edge frequencies. Equality across enabled outgoing edges propagates positive mass along paths to a closed strongly connected component. [A3PartialRecurrence.lean](../Agafonov/Becher/A3PartialRecurrence.lean) | Recurrence for every infinite defined run fair on its enabled edges. |
| Álvarez–Becher–Carton, Lemmas 9–10 and 13 | Split the buffer graph by the activity of its tapes. Normalize weights in each closed component, and use completeness for existence of inverse traces. | Equivalent on the stated active or complete domains, with corrected connectivity, weights and existence at the boundaries. |
| Álvarez–Becher–Carton, Propositions 17–19 and Lemma 21 | Count finite prefixes of total copying emissions. A sharper fixed-pattern estimate gives the finite joint bound, and an explicit large threshold ensures both tolerance inequalities. The horizon criterion then uses the total emissions. | Restricted scope for the probabilities and stronger horizon criterion for total emissions. |
| Álvarez–Becher–Carton, Theorem 2, Algorithm 22 and Proposition 23 | Construct the pair using rational finite-horizon tests and a least-maximizing-child rule. The estimate counts work under a declared inspection charge. | Equivalent computable existence for alphabets of size at least two. The work estimate concerns the rational exhaustive construction under the declared charge. |
