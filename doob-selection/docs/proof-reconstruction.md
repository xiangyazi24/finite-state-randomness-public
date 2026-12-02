# Proof reconstruction: non-anticipating selection preserves Bernoulli measure

## 1. Exact semantics

Let A be a finite alphabet. Write p(a)=μ({a}), where μ is a probability measure
on the discrete alphabet A, and let P=μ^N be the iid product measure.

A history strategy τ is evaluated on the prefix preceding the current letter.
Equivalently, a selector has a state q, a state update δ(q,a), and a retain
predicate K(q). Its finite selection operation is

- select(q,[]) = []
- select(q,a::u) = a::select(δ(q,a),u) if K(q)
- select(q,a::u) = select(δ(q,a),u) otherwise

There is no restriction on the state type. A literal history predicate is
realized by q being the input history, δ(q,a)=q++[a], and K(q)=τ(q). Thus the
current letter is not available to the decision whether to retain itself.

For an infinite input x, put O_n(x)=select(q₀,x[0:n]). These finite outputs are
prefix-monotone. Define

D = {x : for every k there exists n with |O_n(x)|≥k}.

Exactly on D there is a unique infinite output y such that every O_n(x) is its
prefix of length |O_n(x)|. `partialOutput` is this map on the subtype D.
`selectedPreimage M B` includes an input only when its output is infinite and
belongs to B. It never assigns a fabricated infinite output to a terminating
run.

## 2. Finite-horizon probability bound

For a finite word v define p(v) as the product of its letter weights. The empty
word has mass one. Let F(n,q,v) be the probability that selection of n iid
letters from state q already has v as a prefix. Then

F(n,q,v) ≤ p(v).

The induction is on n, uniformly in q and v. Empty v has probability one. For
nonempty v=b::v' and n=0 the event is impossible. At a successor horizon:

- If K(q) is false, the current letter is ignored. The recursion averages
  F(n,δ(q,a),v) with weights p(a). The induction bound and ∑p(a)=1 give p(v)
- If K(q) is true, only the current letter a=b can match the requested first
  output symbol. The remaining probability is p(b)F(n,δ(q,b),v'), bounded by
  p(b)p(v')=p(v)

The proof never divides by p(a) or p(v). It remains valid on the boundary of
the probability simplex. It does not assume selection ever resumes.

The formal development first proves this recursion and then proves it equals
the ordinary finite product sum. It separately calculates input-cylinder
masses under `Measure.infinitePi`. Consequently the finite weighted estimate
is connected to the actual probability measure, rather than being left as an
uninterpreted combinatorial expression.

## 3. Measurability and unbounded horizon

Every finite input-history event is a preimage under the finite coordinate map
x↦x[0:n]. Since the alphabet is finite discrete, every such event is measurable.
In particular,

D = intersection over k of union over n of {x : |O_n(x)|≥k}

is measurable.

Let E(n,v) be the finite-horizon event from the preceding section. The sets
E(n,v) increase with n. Continuity from below gives

P(union over n of E(n,v)) = sup over n of P(E(n,v)) ≤ p(v).

To prove output measurability, temporarily extend the output outside D to a
constant stream with default letter a. For x∈D, its kth output letter is b iff
some finite output O_n(x) has kth entry b. This is a countable union of finite
history events. On the complement of D the value is the known constant a.
Every coordinate, and hence the whole total representative, is measurable.
Restriction to D gives measurability of the genuine partial map.

## 4. The partial output measure

Restrict before mapping:

ν = (P restricted to D) mapped by the total representative.

For a measurable B this gives

ν(B) = P({x∈D : T(x)∈B}).

The definition does not depend on the default letter. Its total mass is
exactly P(D). An output-prefix cylinder C_v has partial inverse image contained
in the unbounded-horizon event from section 3. Therefore ν(C_v)≤P(C_v).

At this point there is only a cylinder bound. It must not silently be promoted
to a bound for all measurable sets.

## 5. Explicit extension to all measurable sets

Let C consist of all sets determined by some finite prefix. Equivalently, its
members are arbitrary finite unions of equal-length prefix atoms. Prefixes
can be extended to a common horizon, proving closure under union and set
difference. Thus C is a set algebra. Each coordinate event belongs to C, so C
generates the product sigma-algebra.

The atom bounds add over the finite disjoint partition at a fixed horizon,
yielding ν(B)≤P(B) for every B∈C.

For arbitrary measurable S and ε>0, approximate S by B∈C in the combined finite
measure P+ν, so that (P+ν)(B symmetric-difference S)<ε. Then

ν(S) ≤ ν(B)+ν(S\B)
     ≤ P(B)+ν(S\B)
     ≤ P(S)+P(B\S)+ν(S\B)
     ≤ P(S)+(P+ν)(B symmetric-difference S)
     < P(S)+ε.

Let ε decrease to zero. This proves ν≤P as measures. The formal approximation
step uses Mathlib's checked set-ring approximation theorem. The construction
of the required algebra and the proof that it generates the correct
sigma-algebra are supplied in this stage.

## 6. A.e.-infinite output gives equality

If P(D)=1 then ν and P both have total mass one. Since ν≤P, finite-measure
additivity on S and its complement forces ν(S)=P(S). Hence ν=P.

The total representative agrees with the partial map on D, and its extra
values occur only on a null set. Consequently it is measure-preserving too.
Any other totalization agreeing with the selected output on D has the same
pushforward. The actual partial inverse-image theorem does not expose an
arbitrary default value.

The theorem also extends to the completed sigma-algebra. Domination makes ν
absolutely continuous with respect to P, so P-null-measurable output sets are
ν-null-measurable. Quasi-measure-preserving preimages and restriction to D
prove their partial inverse images null-measurable, and the same inequalities
and equality follow. These completion statements are checked explicitly.

## 7. Scope and source status

This closes the measure-theoretic claim in HLMS Theorem 2.1 and provides the
unconditional partial-measure control needed when an infinite output cannot
be assumed a.e. It includes the finite-word weighted inequality separately
identified in Agafonov's original proof chain.

It does not prove pointwise preservation of normality by arbitrary history
strategies. Such a claim would be stronger and false in general. The normality
and finite-state arguments elsewhere in the Agafonov development remain
separate dependencies.

This is a source-grounded reconstruction, not a transcription of Doob's 1936
proof. The supplied HLMS PDF has been inspected directly. The original Doob
full text has not been inspected in this task, so the attribution and historical
scope still require that separate primary-source audit.
