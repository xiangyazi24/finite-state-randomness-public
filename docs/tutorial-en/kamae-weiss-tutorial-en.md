---
title: "A Modern Tutorial on the Kamae Weiss Normality Preservation Theorem"
subtitle: "From selection rules and residual classes to the formalized finite betting set proof"
author: "Research tutorial"
date: "October 2, 2026"
lang: en-US
---

# What this tutorial explains

The Kamae–Weiss theorem addresses a concrete question: if we select symbols from a normal sequence, deciding whether to keep the next symbol from the prefix already read, when is the resulting subsequence still normal?

The answer has two independent conditions. First, whenever the rule is ready to keep the next symbol, it can have only finitely many distinct types of future behavior. Second, on the particular input under consideration, selection must not become so sparse that its lower density is zero. Apart from these requirements, the rule may have infinitely many non-selecting states, and the gaps between successive selections may be arbitrarily long.

This tutorial first turns that description into a precise mathematical statement, then explains in full the proof checked in Lean in the repository. Its central ingredient is a gambling lemma for an arbitrary state space with only finitely many betting states. A suffix envelope handles arbitrarily long stretches without betting, so there is no need to force an infinite-state machine into a finite-state model.

**Scope of the proof.** The binary version corresponds to the main theorem of the 1975 paper; the repository also proves the version for every uniform finite base $b\ge2$. We explain the formalized alternative proof. The original route through natural extensions, entropy, and long waiting intervals has not been formalized line by line, and completing the main theorem does not automatically verify the paper's additional examples.

**How to read this tutorial.** On a first reading, use Sections 1–6 to establish the model, then read the proof in Sections 7–10. Section 11 explains the gambling characterization. Sections 12–15 connect the original paper, the Lean declarations, and the limits of the verification. The mathematics requires only finite words, limits, finite sums, concavity of the logarithm, and basic automata concepts; the guide to the original proof in Section 12 also mentions measure theory.

**Pinned version.** Every claim of verification refers to commit [`ae2a38d`][commit] and its [acceptance record][receipt]. This pins down the definitions, declaration names, and verification scope for individual checks. The new worked examples are mathematical explanations in this tutorial; unless explicitly stated, we do not claim that they have corresponding Lean example files.

# 1 Normal sequences in Cantor space

## 1.1 Infinite sequences and finite words

Fix a finite alphabet

$$A=\{0,1,\ldots,b-1\},\qquad b\ge 2.$$

Write $A^{\mathbb N}$ for the space of infinite sequences. We use zero-based indexing:

$$x=(x_0,x_1,x_2,\ldots),\qquad
x[0:n)=x_0x_1\cdots x_{n-1}.$$

The set of finite words is $A^*$, the empty word is $\varepsilon$, and concatenation is written $uv$. In particular, $x[0:0)=\varepsilon$. Give the finite alphabet the discrete topology and $A^{\mathbb N}$ the product topology; in the binary case this is the usual Cantor space. Here the word “space” primarily organizes sequences and finite observations. It does not require the input to be randomly generated.

A word $w\in A^m$ determines a cylinder set

$$[w]=\{x\in A^{\mathbb N}:x[0:m)=w\}.$$

For the uniform Bernoulli product measure $\mu$, we have $\mu([w])=b^{-m}$. The left shift $T$ is defined by $(Tx)_i=x_{i+1}$.

## 1.2 Normality means correct frequencies for all fixed finite blocks

Define the sliding block count by

$$N_w(x,n)=\#\{0\le i<n:x[i:i+|w|)=w\}.$$

A **normal sequence** is one for which every finite word $w$ satisfies

$$\lim_{n\to\infty}\frac{N_w(x,n)}{n}=b^{-|w|}. \tag{1}$$

This is an overlapping count: in $000$, for example, $00$ has two consecutive starting positions. Notice also that it is the starting position $i<n$ that is restricted; the final windows may extend beyond position $n$. For a nonempty word $w$, counting only windows wholly contained in $x[0:n)$ changes the count by at most $|w|-1$ and hence does not change the limit.

The empty word has length zero and matches at every starting position, so $N_\varepsilon(x,n)=n$, with frequency $1$. It causes no exception, but will play a crucial role in the definition of residual classes.

Equation (1) says equivalently that $x$ is a generic point for $(A^{\mathbb N},T,\mu)$: cylinder frequencies along this single orbit agree with $\mu$. The original paper calls a binary real $0.x_1x_2\cdots$ a normal number. We work directly with digit streams to avoid the additional notation for real expansions.

Normality does not mean passing every algorithmic randomness test. It controls the asymptotic frequency of every fixed finite block, gives no uniform rate of convergence, and does not assert that every selection method preserves frequencies.

## 1.3 The consequence we actually use

For any real-valued function $F:A^k\to\mathbb R$, normality gives

$$\frac1n\sum_{i=0}^{n-1}F(x[i:i+k))
\longrightarrow b^{-k}\sum_{w\in A^k}F(w). \tag{2}$$

To prove this, group terms according to the word in the window. The left side becomes

$$\sum_{w\in A^k}\frac{N_w(x,n)}nF(w).$$

This is a finite sum, so limits can be taken term by term. The function $F$ may have negative values. It need not be an indicator function, and no prior independence assertion is needed. The corresponding Lean declaration is `IsNormal.windowAverage_tendsto`.

# 2 Selection must occur before reading the current symbol

## 2.1 Specifying a selection rule by a language

A selection rule is an arbitrary set $S\subseteq A^*$. At input position $i$, we have seen $x[0:i)$ but have not yet read $x_i$. The rule is

$$\text{keep }x_i\quad\Longleftrightarrow\quad x[0:i)\in S. \tag{3}$$

Thus $\varepsilon\in S$ determines exactly whether $x_0$ is kept. The rule may use the entire past, but it may not first inspect the current symbol and then decide whether to keep it. This is called pre-read selection, and is also often called oblivious selection.

“Keep exactly the $1$s” is not a rule permitted by (3), because it reads the very symbol whose selection is being decided. “Keep the next symbol whenever the previous symbol was $1$” is permitted. This distinction is a substantive hypothesis of the theorem, not an indexing convention.

## 2.2 The automaton model and exact output

A state machine can represent the rule:

$$M=(Q,q_0,\delta,\kappa),$$

where $\delta:Q\times A\to Q$ is the transition function and $\kappa:Q\to\{0,1\}$ determines whether to keep a symbol. If $q_i$ is the state before reading position $i$, then

$$\text{first use }\kappa(q_i)\text{ to decide whether to output }x_i,
\qquad q_{i+1}=\delta(q_i,x_i).$$

There is no assumption that $Q$ is finite. For an arbitrary $S$, take $Q=A^*$, with the prefix already read as the state, and append each newly read symbol. This is the repository's `languageSelector S`.

Write $\operatorname{sel}_M(x[0:n))$ for the finite output produced from the first $n$ input symbols, and define its length by

$$\ell(n)=|\operatorname{sel}_M(x[0:n))|.$$

Then $0\le\ell(n)\le n$, and $\ell(n+1)-\ell(n)$ is either $0$ or $1$. To say that $M$ produces an infinite output $y$ means precisely

$$\operatorname{sel}_M(x[0:n))=y[0:\ell(n))\qquad\text{for every }n. \tag{4}$$

Lean's `Produces` records equality of the complete words, not merely equality of their lengths. When the output length is unbounded, an infinite stream satisfying (4) exists and is unique.

## 2.3 Matching the original indexing to Lean

The original paper indexes from $1$ and writes the selected positions as $t_1<t_2<\cdots$. Its $t_j$ is therefore also the minimum input length that must be read to obtain the first $j$ output symbols. We retain this one-based $t_j$, while keeping zero-based input and output streams:

$$t_j=\min\{n:\ell(n)\ge j\},\quad j\ge1,
\qquad y_{j-1}=x_{t_j-1}. \tag{5}$$

Because at most one symbol is output at each step, $\ell(t_j)=j$ and $\ell(t_j-1)=j-1$. In Lean:

- `outputTime h j` is the $t_j$ of (5); `outputTime h 0 = 0` is defined separately
- `selectedStream h k = x (outputTime h (k+1) - 1)`
- `outputTime_succ_eq_iff` verifies both that this position is kept and that exactly $k$ output symbols precede it

Do not treat `outputTime h j` directly as a zero-based input index: the actual index is one less.

# 3 Residual languages record future behavior

## 3.1 Current acceptance alone is not enough

For a prefix $u$, its right residual language is

$$u^{-1}S=\{w\in A^*:uw\in S\}.$$

Define right residual equivalence by

$$u\sim_S v
\quad\Longleftrightarrow\quad
\forall w\in A^*,\;uw\in S\ \Longleftrightarrow\ vw\in S. \tag{6}$$

Starting from $u$ or $v$, every common future continuation must lead to the same selection decision. Merely knowing that $u$ and $v$ currently both belong to $S$ does not establish equivalence.

Substituting $w=\varepsilon$ into (6) gives only

$$u\sim_S v\ \Longrightarrow\ (u\in S\Longleftrightarrow v\in S).$$

This implication goes in one direction. The empty word ensures that each equivalence class is either wholly inside $S$ or wholly outside it.

## 3.2 Two different finiteness assertions

Define

$$E=A^*/{\sim_S},\qquad K=\{[u]\in E:u\in S\}.$$

The original paper writes $K$ as $S/{\sim_S}$. It is a subset of the full residual-state space $E$, not a quotient obtained by choosing a different, weaker equivalence relation.

The quotient state machine is

$$q_0=[\varepsilon],\qquad\delta([u],a)=[ua],
\qquad\kappa([u])=1\Longleftrightarrow [u]\in K.$$

Equation (6) makes the transition well defined: $u\sim_S v$ implies $ua\sim_S va$. On every finite input this machine outputs exactly the same word as the original prefix machine.

We must distinguish:

- **$E$ is finite.** The entire rule can be implemented by a finite-state automaton. This is the classical Myhill–Nerode situation for a regular language
- **$K$ is finite.** Only the accepting residual classes, those ready to keep the next symbol, are finite in number. There may be infinitely many non-accepting residual classes

Kamae–Weiss assumes the second condition. Having only finitely many selected prefixes would certainly suffice, but is much stronger than necessary; usually $S$ itself is infinite.

## 3.3 One accepting class with an infinite full quotient

To separate the two finiteness conditions, let

$$P=\{1\}\cup\{0^n1^n:n\ge1\},\qquad S=P^*.$$

The set $P$ is a prefix code: no codeword is a proper prefix of another codeword. Every $u\in P^*$ ends at a complete codeword boundary, so

$$uw\in P^*\quad\Longleftrightarrow\quad w\in P^*.$$

The reason is unique parsing for a prefix code: once $u$ has been read, the remainder $w$ must also parse into complete codewords. Thus every accepting word is equivalent to $\varepsilon$, and $|K|=1$.

On the other hand, the prefixes $0,00,000,\ldots$ have pairwise distinct residual classes. If $m<n$, the continuation $1^m$ gives $0^m1^m\in P$, but $0^n1^m\notin P^*$. Hence $[0^m]\ne[0^n]$, and the full quotient $E$ is infinite.

**This example only tests the distinction between state spaces.** We do not claim that it produces a proper output on a normal input. Applying the theorem still requires a separate properness check. Confusing “one accepting class” with “one state” would miss exactly this distinction.

## 3.4 A selection rule that genuinely uses an infinite full quotient

Here is an example satisfying all the hypotheses of the main theorem. The states are nonnegative integers $h$, the initial state is $0$, and the transitions are

$$\delta(h,0)=h+1,\qquad \delta(h,1)=\max(h-2,0).$$

Select only when the pre-read state satisfies $h\le1$. Think of $h$ as a counter: a zero increases it by one, and a one decreases it by two, without going below zero. Let $S$ be the set of all finite words after which the counter is at most one.

Every state $h$ is reachable by $0^h$, and distinct states have distinct residual behavior. Given $m<n$, choose $e\in\{0,1\}$ so that $m+e$ is odd, and put $r=(m+e-1)/2$. The continuation $0^e1^r$ takes state $m$ to $1$ and state $n$ to at least $2$, distinguishing them. The full residual quotient is genuinely infinite, while the accepting residual classes are exactly $0$ and $1$.

On every normal binary input, this rule produces a proper output. We can establish this directly. Let $Z(n)$ and $O(n)$ count zeros and ones in the first $n$ symbols, and let $h_n$ be the counter height after reading them. Regard each one as first subtracting two and then applying a correction to keep the height nonnegative: the correction is $2$ at pre-read state zero, $1$ at state one, and $0$ otherwise. If $R(n)$ is the total correction, then

$$h_n=Z(n)-2O(n)+R(n)\ge0.$$

Only selecting states can contribute a positive correction, and each correction is at most $2$. Thus $R(n)\le2\ell(n)$, giving

$$2\ell(n)\ge2O(n)-Z(n)=3O(n)-n.$$

Normality gives $O(n)/n\to1/2$, and hence

$$\liminf_{n\to\infty}\frac{\ell(n)}n\ge\frac14>0.$$

This is the properness condition of the next section. Meanwhile, arbitrarily long zero blocks in a normal input push the height arbitrarily high and create arbitrarily long stretches without selection. This example therefore has an infinite full quotient, infinitely many actually visited states, finitely many accepting classes, a proper output, and unbounded gaps. Kamae–Weiss guarantees that its output is normal.

This counter example and its short proof are new explanations for this tutorial. They are not presented as an example from the original paper or as a separately encoded Lean example.

# 4 What properness requires

## 4.1 Finite upper limit and positive lower density

The original paper calls the output a proper subsequence when

$$\limsup_{j\to\infty}\frac{t_j}{j}<\infty. \tag{7}$$

This is a limsup condition; it does not require $t_j/j$ to converge. We retain the term properness to avoid suggesting a stronger condition.

Let $W=\{t_1,t_2,\ldots\}\subseteq\mathbb N_{\ge1}$. Then $\ell(n)=|W\cap\{1,\ldots,n\}|$, and (7) is equivalent to

$$\underline d(W)=\liminf_{n\to\infty}\frac{\ell(n)}n>0. \tag{8}$$

The repository uses an integer formulation that avoids difficulties with the initial segment and real division:

$$\exists c\in\mathbb N_{>0}\;\exists N\;\forall n\ge N,
\qquad n\le c\ell(n). \tag{9}$$

This is `ProperOutput`. It immediately implies that the output is infinite.

## 4.2 A short proof of the equivalences

If (9) holds, substitute $n=t_j$ and use $\ell(t_j)=j$. For sufficiently large $j$, this gives $t_j\le cj$, so (7) follows.

Conversely, suppose $t_j\le Cj$ for sufficiently large $j$. For an arbitrary sufficiently large input length $n$, put $j=\ell(n)$. Since the next output has not yet been produced,

$$n<t_{j+1}\le C(j+1)\le 2Cj$$

whenever $j\ge1$. Enlarging the constant to a positive integer gives (9). This explains why a linear constraint on all prefixes still holds even when $n$ falls inside a long gap between selections.

Finally, (9) gives $\ell(n)/n\ge1/c$. If (8) holds, take a positive number strictly below the lower limit and then choose a sufficiently large integer $c$ to recover (9). The density need not converge.

Lean first proves `properOutput_iff_outputTime_linear`, then proves `properOutput_iff_limsup_selectedIndexRatio` in the extended nonnegative reals $\mathbb R_{\ge0}\cup\{\infty\}$. Extended reals allow a genuine distinction between a finite upper limit and $\infty$.

## 4.3 Properness allows arbitrarily long gaps

**An example directly covered by the theorem.** On a binary input, keep the next symbol whenever the previous symbol was $1$, and do not select initially. Thus

$$S=\{u\ne\varepsilon:u\text{ ends in }1\}.$$

There are only two residual states and one accepting state. On any normal binary input, the prefix frequency of $1$ tends to $1/2$, so $\ell(n)/n\to1/2$ and the output is proper.

But a normal input contains arbitrarily long blocks $0^r$. Within a zero block of length $r$, after its first zero, at least $r-1$ positions are not kept because their preceding symbol is zero. Every fixed zero block also occurs infinitely often. The selection gaps are therefore unbounded. This example simultaneously has a normal input, finitely many accepting classes, and properness, disproving the inference that these conditions imply bounded gaps.

**The distinction is also clear for position sets alone.** Delete the intervals

$$[2^r,2^r+r)\cap\mathbb N,\qquad r\ge1,$$

from the positive integers. Up to $n$, at most $\sum_{r\le\log_2 n}r=O((\log n)^2)$ points are removed. The remaining set has density $1$, yet has increasingly long gaps. This example only distinguishes density from gaps; we do not claim that the associated length-based rule has finitely many accepting residual classes.

## 4.4 Properness does not require convergent density

Take the position set

$$W=\bigcup_{r\ge0}[4^r,2\cdot4^r)\cap\mathbb N.$$

At each factor-of-four scale, keep one interval and skip the next. The densities at cutoffs $4^r$ and $2\cdot4^r$ tend to $1/3$ and $2/3$, respectively. Between these endpoints the density increases or decreases monotonically. Thus the lower density is $1/3$ and the upper density is $2/3$: properness holds, but density does not converge. Again, this is a position-set example, without a claim of finitely many residual classes.

# 5 Three related theorems

## 5.1 Agafonov's finite-state selection theorem

If the entire selector state space $Q$ is finite, the input $x$ is normal, and the output is infinite, then the output is normal.

Properness need not be an additional hypothesis. The repository's `Selector.normal_infinite_proper` derives properness from normal input, finite state space, and infinite output, before completing the selection-preservation proof. Positive lower density is a conclusion here, not a hidden added premise.

## 5.2 The Schnorr–Stimm finite-state gambling characterization

In our uniform-alphabet model with fairness at every state, a finite-state gambler on a normal input has capital that is eventually constant or eventually bounded above by an exponentially decreasing sequence. More precisely, either there is an $N$ such that

$$C(n+1)=C(n)\quad\text{for every }n\ge N,$$

or there is an $r$ with $0<r<1$ such that

$$C(n)\le r^n\quad\text{for every sufficiently large }n.$$

If zero multipliers are allowed, capital stays zero after bankruptcy and fits the first case. The two descriptions need not be mutually exclusive when capital is zero.

Conversely, on a non-normal input there is a strictly positive, fair, finite-state gambler and some $R>1$ such that

$$C(n)>R^n\quad\text{at arbitrarily late times}. \tag{10}$$

“At arbitrarily late times” means infinitely often. It does not say that capital grows exponentially at every step after some cutoff. The Kamae–Weiss proof below needs only a weaker part of this characterization: normal input forbids positive exponential growth, and forbidding positive exponential growth for all finite-state gamblers suffices to establish normality.

This tutorial retains the terms **normal sequence / normal number** and **finite-state gambler** used in the existing translation notes. We write $C$ for capital, the **asset function** of the existing translation; this only explains our notation and does not change that translation's wording. The [translation review][translation] separately distinguishes transcription issues, mathematical issues in the original, and deliberate terminology choices.

## 5.3 The main Kamae–Weiss theorem

**Theorem.** Let $S\subseteq A^*$, with finitely many accepting residual classes $K=S/{\sim_S}$. If $x$ is normal and the output $y$ selected by $S$ on $x$ is proper, then $y$ is normal.

The binary alphabet $A=\{0,1\}$ gives the main theorem of the 1975 paper; the present verification also covers every uniform finite alphabet. It relaxes Agafonov's state-space condition while explicitly retaining properness. The finite-state conclusion “infinite implies proper” cannot be transferred unconditionally to the infinite-state setting.

When $|K|=1$, the original paper calls this the renewal case. This concerns common future behavior upon returning to an accepting state. It does not mean that the entire machine has only one state.

**The quantifiers matter.** Finitely many accepting residual classes is a property of the rule $S$. Properness is a property of that rule on the particular input $x$. The theorem holds pointwise for every normal input satisfying these conditions, not merely almost everywhere under Bernoulli measure.

# 6 Why the proof must control selection density

Suppose an output gambler earns roughly $\exp(\eta k)$ after the first $k$ output symbols. If obtaining that output takes $n$ input symbols, lifting the strategy to the input gives only about $\exp(\eta k/n)$ as its per-input-symbol growth factor.

If $k/n$ can approach zero, a clear exponential advantage on the output may be diluted by arbitrarily long waiting on the input. Equation (9) gives $k/n\ge1/c$, exactly preventing this dilution. It does not require each individual wait to be short.

Merely assuming infinitely many selections is generally far too weak. For example, start with any normal binary sequence and change every digit at a square-number position to zero. The modified positions have density zero. For a word of length $m$, each changed position affects at most $m$ windows, so the change in block frequency tends to zero and the modified input remains normal. Yet the fixed rule selecting all square-number positions produces an all-zero output.

This fixed-position rule is pre-read, but not proper. The example shows that infinite output alone cannot replace density control. It does not establish whether properness can be removed under the additional restriction of finitely many accepting residual classes: the square-position rule does not satisfy the finite-class hypothesis needed here. Stronger or different statements require a separate proof and cannot be inferred from this example.

# 7 The gambling model and finite betting sets

## 7.1 The fair multiplier model

A strictly positive, fair gambler consists of a state set $Q$, a transition function $\delta$, and multipliers

$$g:Q\times A\longrightarrow\mathbb R_{>0},\qquad
\sum_{a\in A}g(q,a)=b\quad\text{for every }q. \tag{11}$$

Capital starts at $1$. When the gambler reads a symbol $a$, it first multiplies its capital by $g(q,a)$ and then moves to $\delta(q,a)$. Write $C_q(w)$ for the capital after reading a finite word $w$ from state $q$. It is defined recursively by

$$C_q(\varepsilon)=1,\qquad
C_q(au)=g(q,a)C_{\delta(q,a)}(u). \tag{12}$$

“Fair” means that if the next symbol is uniform on $A$, the conditional mean multiplier is $1$. This is an explicit axiom at every state, including unreachable states; we do not infer fairness at all states from a capital identity along a particular run.

If $g(q,a)=1$ for every $a$, we call $q$ a neutral state: this step leaves capital unchanged. The state can still be updated, allowing the gambler to remember the past.

## 7.2 What is actually finite in the new lemma

Suppose there is a finite set $B\subseteq Q$ such that

$$q\notin B\quad\Longrightarrow\quad g(q,a)=1
\quad\text{for every }a. \tag{13}$$

We call $B$ a finite betting set; it may contain states that are in fact neutral. Here $Q$ may be infinite and need not even be countable. All we require is that every potentially non-neutral **actual state** belongs to $B$.

“There are only finitely many multiplier vectors” is not an adequate replacement for this condition: even if two states currently use the same multipliers, their subsequent transitions and betting times may be completely different. The envelope below computes the capital over an entire future segment starting from each specific state in $B$, so what we need is a finite set of states together with their subsequent dynamics.

**Finite betting set lemma.** Under these assumptions, for every normal input and every initial state $q$,

$$\forall\eta>0\ \exists N\ \forall n\ge N,
\qquad\frac{\log C_q(x[0:n))}{n}<\eta. \tag{14}$$

This rules out a positive upper exponential growth rate. It does not claim that the ratio converges to zero: a losing strategy can certainly have a negative limit. Finite-state gamblers are a special case, obtained by taking $B=Q$.

# 8 A suffix envelope eliminates unbounded waiting

## 8.1 Defining the envelope

For a finite word $w$, define

$$E(\varepsilon)=1,\qquad
E(au)=E(u)+\sum_{q\in B}C_q(au). \tag{15}$$

If $|w|=k$, expanding the recursion gives

$$E(w)=1+\sum_{i=0}^{k-1}\sum_{q\in B}C_q(w[i:k)). \tag{16}$$

Every nonempty suffix and every possible betting state contributes one capital term. There are $k$ choices of starting position and $|B|$ choices of betting state. Formally, this looks like paying for many candidate explanations at once; the crucial point is that the mean of these costs grows only linearly.

The envelope is merely an upper-bound function. It need not itself be a finite-state gambler, nor need it satisfy the fair multiplier identity. There is no need to construct an additional finite-state machine that does not actually exist in order to prove the envelope useful.

## 8.2 The envelope dominates every initial state

We prove

$$C_q(w)\le E(w)\qquad\text{for all }q\in Q,w\in A^*. \tag{17}$$

Proceed by induction on word length. For the empty word, both sides equal $1$. Now let $w=au$:

- If $q\in B$, then $C_q(au)$ is one of the summands in (15). All the other terms are nonnegative, so it is at most $E(au)$
- If $q\notin B$, the first step is neutral, and (12) gives $C_q(au)=C_{\delta(q,a)}(u)$. By the induction hypothesis, this is at most $E(u)$, which is in turn at most $E(au)$

This already covers arbitrarily long stretches of neutral transitions. Intuitively, if the run never reaches $B$ within the window, its capital is $1$; if it first reaches $B$ somewhere in the window, the capital earned on the suffix starting there is already listed in (16). There is no assumption that “the next bet must occur within a certain number of steps.”

## 8.3 Fairness gives the envelope only a linear mean cost

First, fairness and induction give, for every $q$ and $r\ge0$,

$$\sum_{v\in A^r}C_q(v)=b^r. \tag{18}$$

This does not require $Q$ to be finite, because the only variable being summed over is the input word. When we average uniformly over all words of length $k$, the capital term for each fixed suffix length has mean $1$. Substituting into (16) gives

$$b^{-k}\sum_{w\in A^k}E(w)=1+k|B|. \tag{19}$$

Strict positivity ensures that $E(w)>0$. Concavity of the logarithm gives

$$b^{-k}\sum_{w\in A^k}\log E(w)
\le\log\left(b^{-k}\sum_{w\in A^k}E(w)\right)
=\log(1+k|B|). \tag{20}$$

The repository proves this inequality in finite-sum form, using the inequality $\log t\le t-1$ as its foundation. It does not assume an unverified entropy result.

What we obtain here is not a constant independent of $k$, but a logarithmic cost. That is enough, because

$$\frac{\log(1+k|B|)}k\longrightarrow0. \tag{21}$$

# 9 From fixed-window bounds to the growth rate along the entire input

## 9.1 Logarithmic increments and boundary error

Along the actual run, define

$$A(n)=\log C_q(x[0:n)),\qquad A(0)=0.$$

Since both $B$ and the alphabet are finite, and the logarithmic multipliers outside $B$ are zero, there is an $L\ge0$ such that every step satisfies

$$|A(n+1)-A(n)|\le L.$$

For example, we can simply take

$$L=\sum_{q\in B}\sum_{a\in A}|\log g(q,a)|.$$

Fix a window length $k$. The capital multiplier over the actual window starting at position $i$ is $C_{q_i}(x[i:i+k))$, so

$$A(i+k)-A(i)=\log C_{q_i}(x[i:i+k))
\le\log E(x[i:i+k)). \tag{22}$$

Sum over $i=0,\ldots,n-1$. The left-hand side satisfies the exact identity

$$\begin{aligned}
\sum_{i=0}^{n-1}(A(i+k)-A(i))
&=\sum_{j=0}^{k-1}(A(n+j)-A(j))\\
&=kA(n)+\sum_{j=0}^{k-1}(A(n+j)-A(n))
-\sum_{j=0}^{k-1}A(j).
\end{aligned} \tag{23}$$

The boundary terms at each end are bounded by $\sum_{j<k}jL$. The repository uses the convenient, loose combined bound $2k^2L$, yielding

$$kA(n)\le\sum_{i=0}^{n-1}\log E(x[i:i+k))+2k^2L. \tag{24}$$

The windows may extend beyond input length $n$; the infinite stream supplies these symbols, and the boundary terms are retained precisely to account for them.

## 9.2 The order of the two limits

Fix $k\ge1$ and divide (24) by $kn$. The fixed-window averaging formula (2) for normality and (20) give

$$\limsup_{n\to\infty}\frac{A(n)}n
\le\frac{\log(1+k|B|)}k. \tag{25}$$

We first hold $k$ fixed and let $n\to\infty$, so that $2kL/n\to0$. Only then do we use (21) to choose $k$ sufficiently large, obtaining (14). We cannot simply allow $k=k(n)$ to grow together with $n$ without a uniform error estimate.

We can also avoid limsup notation entirely and follow Lean's quantifier order:

1. Given a target error $\eta>0$
2. Choose a fixed $k\ge1$ such that $\log(1+k|B|)<k\eta$
3. Use convergence of the average for this fixed window, together with the vanishing boundary term, to find a sufficiently large $N$
4. For every $n\ge N$, the right-hand side of (24), divided by $n$, is strictly less than $k\eta$, and hence $A(n)/n<\eta$

“Choose $k$ first, then choose $N$” is the quantifier order of the error argument; “fix $k$, take the limit in $n$, and finally increase $k$” is the limit formulation of the same argument. The two are consistent.

This completes the finite betting set lemma. The difficulty posed by a potentially infinite state space has now been resolved.

# 10 Lifting an output gambler to the input

## 10.1 The product machine

We first prove a machine theorem that is more general than the language formulation. Suppose the selector $M$ has full state space $Q$, and its set of selecting states

$$K_M=\{q\in Q:\kappa(q)=1\}$$

is finite. Let $G$ be any strictly positive, fair, finite-state gambler on the output stream, with finite state set $R$.

Construct product states $(q,r)\in Q\times R$ on the input:

- If $q\in K_M$, use the output gambler's multiplier $g(r,a)$ and update $r$ to $\delta_G(r,a)$
- If $q\notin K_M$, use multiplier $1$ and leave $r$ unchanged
- Whether or not the symbol is selected, update the selector state $q$ as usual

The new gambler is strictly positive and fair. All potentially non-neutral states belong to

$$B=K_M\times R,$$

which is finite, even though $Q\times R$ may be infinite.

## 10.2 Exact equality of capital

Induction on words gives, for every finite input word $u$,

$$C_{\mathrm{lift}}(u)=C_G(\operatorname{sel}_M(u)). \tag{26}$$

In particular, if $M$ produces $y$,

$$C_{\mathrm{lift}}(x[0:n))=C_G(y[0:\ell(n))). \tag{27}$$

This is an exact identity, not an asymptotic approximation. When an unselected symbol is skipped, neither the output gambler's capital nor its internal state changes, so its context is not miscounted.

## 10.3 The only place properness is used

Write the logarithmic capital after the first $k$ output symbols as

$$B_G(k)=\log C_G(y[0:k)).$$

By properness, there is a $c>0$ such that $n\le c\ell(n)$ for all sufficiently large $n$. Given any $\eta>0$, apply the finite betting set lemma to the lifted input gambler with error $\eta/c$.

For sufficiently large $k$, choose an input length $n$ that produces exactly $k$ output symbols, for example $n=t_k$. Since $k\le n$, all eventual conditions on $n$ hold once $k$ is sufficiently large. Equation (27) gives

$$\frac{B_G(k)}n<\frac\eta c,
\qquad n\le ck.$$

The correct derivation multiplies by positive quantities to obtain

$$cB_G(k)<\eta n\le\eta ck,$$

and then divides by the positive quantity $ck$:

$$\frac{B_G(k)}k<\eta. \tag{28}$$

**We have not assumed that $B_G(k)\ge0$.** Logarithmic capital can be negative. In a product containing a quantity of unknown sign, one cannot see $n/k\le c$ and replace that factor without further justification. The cross-multiplication above uses only the positivity of $c,n,k,\eta$, so it covers both winning and losing cases.

Thus every strictly positive, fair, finite-state gambler on the output stream has no positive upper exponential growth rate. The converse direction of the gambling characterization implies that $y$ is normal. This is `Selector.normal_output_of_finite_keep`.

## 10.4 Returning to languages and the original paper

For the rule $S$, use the residual-class machine from Section 3. Its selecting states are exactly $K=S/{\sim_S}$; its complete finite output, properness, and production relation all agree with those of the original prefix machine. The machine theorem therefore immediately gives `kamae_weiss_uniform`.

Taking $b=2$ gives `kamae_weiss`. Then use the properness equivalence already checked in Section 4, together with the indexing bridge (5), to obtain `kamae_weiss_source`: the original paper's formulation with a finite accepting quotient and finite $\limsup t_j/j$.

The entire proof can be summarized as follows:

$$\begin{gathered}
\text{Finitely many accepting residual classes}\\
\Longrightarrow\ \text{finitely many selecting states},\\[4pt]
\text{Finite-state output gambler}\\
\Longrightarrow\ \text{input gambler with a finite betting set},\\[4pt]
\text{Normal input and the envelope lemma}\\
\Longrightarrow\ \text{no positive exponential growth on the input},\\[4pt]
\text{Properness and exact equality of capital}\\
\Longrightarrow\ \text{no positive exponential growth on the output},\\[4pt]
\text{Converse gambling characterization}\\
\Longrightarrow\ \text{normal output}.
\end{gathered}$$

# 11 Why non-normality produces a finite-state winner

This section expands the converse gambling characterization used above, so that the main proof does not hide a crucial premise behind a theorem name. It has already been proved independently in the repository's `GamblingConverse` and its dependency modules, without invoking Kamae–Weiss.

## 11.1 Finding a shortest deviating context

If $y$ is not normal, choose the shortest block length $m+1$ for which uniform frequencies fail. All shorter blocks, in particular all blocks of length $m$, have the correct frequencies. Counting identities over the finite alphabet allow us to find a context $u\in A^m$, a next symbol $a$, and a $\delta>0$ such that

$$U_n=\frac{N_u(y,n)}n\longrightarrow c=b^{-m},$$

while at arbitrarily late values of $n$,

$$V_n=\frac{N_{ua}(y,n)}n\ge cp+\delta,
\qquad p=1/b. \tag{29}$$

If the first deviation found is a block frequency that is too low, the fact that the frequencies of all blocks of the same length sum to one lets us turn it into a frequency that is too high for some other block. Choosing the shortest bad length ensures that the preceding context's frequency is still under control. The empty context $m=0$ is also allowed; in that case, the gambler need only detect a deviation in single-symbol frequency.

## 11.2 Slightly tilting a fair bet

Choose

$$p<q<\min(1,p+\delta/c).$$

When the most recent context equals $u$, use the multiplier

$$\alpha=q/p$$

for symbol $a$, and the common multiplier

$$\beta=(1-q)/(1-p)$$

for each of the other $b-1$ symbols.

Do not bet in any other context. Then $\alpha>\beta>0$, and

$$\alpha+(b-1)\beta=b,$$

so the strategy is strictly positive and fair. It needs to remember only the most recent $m$ symbols and a finite initial phase, so it is finite-state.

The key quantity is

$$g=q\log\alpha+(1-q)\log\beta
=q\log\frac qp+(1-q)\log\frac{1-q}{1-p}>0. \tag{30}$$

This is the relative entropy expression for two distinct Bernoulli parameters. The strict positivity needed here has already been proved using logarithmic inequalities, rather than assumed as an additional entropy axiom.

## 11.3 A lower bound on capital at favorable times

Make the strategy's first $m$ steps neutral. Its next $n$ decisions then correspond exactly to context starting positions $0$ through $n-1$. Its logarithmic capital is

$$\log C(m+n)=N_{ua}(y,n)\log\alpha
+(N_u(y,n)-N_{ua}(y,n))\log\beta.$$

After division by $n$, the right-hand side can be rewritten as

$$U_ng+(V_n-qU_n)(\log\alpha-\log\beta). \tag{31}$$

Since $q c<cp+\delta$ and $U_n\to c$, we eventually have $qU_n<cp+\delta$ and $U_n\ge c/2$. At the times specified in (29), expression (31) is therefore at least $cg/2>0$.

Absorb the finite delay $m$: once $m+n\le2n$, we obtain a positive logarithmic growth rate per symbol, for example at least $cg/4$. Such times still occur arbitrarily late, which directly contradicts (28).

This also explains why the quantifier in “non-normality implies an exponential winner” is infinitely often: a bad block frequency need only deviate along some infinite sequence of times to disprove normality. There is no reason to require a deviation of the same size at every sufficiently late time.

A small implementation distinction is worth explaining. The description above can be understood as first reading $m$ symbols neutrally to establish the context, and then beginning to bet. Lean's concrete construction instead presets the context to $y[0:m)$ and uses `delay m` to freeze it while waiting $m$ steps. This is legitimate: the converse statement first fixes $y$ and then existentially chooses a gambler. It does not require a single preset gambler to beat every non-normal stream; the finite preset information is used only to construct this witness.

# 12 Rereading the 1975 paper

## 12.1 Replace the old notation with fixed modern objects

Read the main objects on pages 101–102 of the original in the following order:

- $a$ or $x$: a fixed normal input stream
- $S$: a set of finite prefixes, determining whether the next symbol is selected
- $E=A^*/{\sim_S}$: all residual states
- $K=S/{\sim_S}$: the finite subset of accepting residual states
- $\beta(i)$: the residual state before reading position $i$
- $W=\{t_1<t_2<\cdots\}$: the set of selected positions, indexed from one
- proper: $\limsup_j t_j/j<\infty$, equivalently positive lower density of $W$

Although $E$ is countable for a finite alphabet, it need not be finite. Writing $E$ and $K$ separately prevents one of the easiest mistakes to make when reading the original.

## 12.2 Density along cutoffs is not relative density

The original often takes limits along an infinite set of cutoffs $U\subseteq\mathbb N$. For a set $D\subseteq\mathbb N$, the relevant expression expands to

$$\sigma_U(D)=\lim_{\substack{n\to\infty\\n\in U}}
\frac{|D\cap\{1,\ldots,n\}|}{n}, \tag{32}$$

when this limit exists. It is not $|D\cap U\cap[1,n]|/|U\cap[1,n]|$. The set $U$ controls the lengths at which the whole prefix is observed, not a sampling restriction on the set being counted.

Likewise, the original notation

$$W-i=\{j:j+i\in W\}$$

means a backward translate, not removing the element $i$ from $W$. Consequently,

$$\bigcup_{i=0}^{k}(W-i)$$

is the set of positions from which a selection is encountered within at most $k$ future steps. In the original's additional condition, requiring the cutoff density of this set to tend to $1$ controls the proportion of long waits. It does not assert a uniform bound on every wait.

The original inherits notation for families of convergent subsequences from an earlier paper, and those definitions must be read together. This tutorial does not invent precise definitions for omitted conventions on the basis of OCR.

## 12.3 What the original measure-theoretic route does

The original combines input symbols and residual states into an extended orbit, then takes limits of empirical measures along suitable cutoff sequences. Because the residual-state space may be infinite, it must first prevent mass from escaping into increasingly remote non-selecting states. The finite neighborhoods of states and the long-wait condition on page 103 serve this purpose.

Pages 103–104 then introduce a natural extension, placing the one-sided process in two-sided time. This allows past symbols and states to be expressed through partitions of a stationary system. Entropy and relations between partitions then yield the necessary conditional independence, after which uniform block frequencies are recovered in the process of returns to accepting states. The remaining argument treats the general case without assuming the extra long-wait condition in advance.

This is a reading guide, not a complete proof or formal verification of every measure-theoretic step in the original. In particular, “the state is determined by the entire past” cannot by itself be taken as sufficient for the conditional independence needed in the limiting extension. Empirical limits with infinitely many states are exactly where careful work is required.

Sections 7–10 of this tutorial follow a different route. Rather than construct state empirical measures or use a natural extension, the finite betting set suffix envelope controls capital directly from the input's finite-block frequencies. The two routes address the same infinite-state difficulty with different tools.

# 13 From mathematical objects to Lean declarations

The names below all refer to the pinned commit. Follow the module links to inspect the actual definitions and hypotheses.

## 13.1 Input and output semantics

- [`Target.lean`][target]: `blockCount` is the sliding-window count; `IsNormal` expresses all block frequencies using integer error inequalities. `RealNormality.lean` verifies equivalence with the usual real-limit formulation
- [`Selector.lean`][selector]: `Selector`, `run`, and `select` specify the pre-read machine and its operations on finite words; `Produces` in [`Stream.lean`][stream] specifies complete output-prefix semantics
- [`KamaeWeissTarget.lean`][kwtarget]: `RightEquivalent`, `FiniteSelectedResiduals`, `languageSelector`, `ProperOutput`, and the binary target proposition `KamaeWeissTheorem`

`FiniteSelectedResiduals S` uses finitely many accepting representatives: every $u\in S$ is right-equivalent to one of them. It does not quantify over a finite list covering all prefixes.

## 13.2 The interface to the original statement

- [`ResidualClasses.lean`][residual]: `ResidualState S` is the full residual quotient; `selectedResidualClasses S` is its accepting subset; `residualSelector S` is the quotient machine
- `finiteSelectedResiduals_iff_finite_classes`: finite representatives are equivalent to a finite accepting quotient
- `finiteSelectedResiduals_iff_finite_keep_states`: a finite accepting quotient is equivalent to finitely many selecting states of the quotient machine
- `residualSelector_select`: the finite output words before and after quotienting are exactly equal
- [`ProperTimes.lean`][times]: `outputTime`, `selectedStream`, and their exact indexing semantics; `properOutput_iff_limsup_selectedIndexRatio` verifies the original limsup formulation of properness
- [`KamaeWeissSource.lean`][sourcebridge]: `KamaeWeissSourceTheorem` states the binary theorem in the original form; `kamaeWeissTheorem_iff_source` verifies equivalence of the two formulations

## 13.3 The three central modules of the new proof

[`FiniteBetting.lean`][betting] corresponds to Sections 7–9:

- `suffixEnvelope` and `capital_le_suffixEnvelope`
- `sum_suffixEnvelope` and `sum_log_suffixEnvelope_le`
- `finiteLogFactorBound` and `log_capital_prefix_le_suffix_envelopes`
- `exists_log_linear_lt`
- `normal_no_exponential_growth_of_finite_betting`

In the last declaration, the input state type `Q` has neither a `Fintype` nor a `Countable` assumption. Finiteness enters through an explicit `Finset Q`, together with the assertion that all multipliers outside it are one. This detail separates the general theorem from its finite-state special case.

[`FiniteSelectedStates.lean`][selected] corresponds to Section 10:

- `Selector.normal_selected_no_exponential_growth_of_finite_keep`
- `Selector.normal_output_of_finite_keep`

Here `hfinite` asserts only `{q | M.keep q = true}.Finite`. The hypothesis `hx` says that the input is normal, `hp` that the output is proper, and `hy` that the complete production relation holds. No extra bounded-gap assumption is hidden in the main conclusion.

[`KamaeWeissTheorem.lean`][theorem] supplies four final entry points:

1. `kamae_weiss_uniform`: the uniform finite-base version for $b\ge2$
2. `kamae_weiss`: the binary target proposition
3. `kamae_weiss_source`: the original formulation with a finite accepting quotient and a finite limsup of the selected-position ratio
4. `existsUnique_normal_kamae_weiss_output`: existence of a unique produced normal output under the same substantive hypotheses

## 13.4 How earlier results are reused

[`PositiveGambler.lean`][gambler] supplies the statewise fair model, multiplication of capital, and the exact lifting identity. [`WindowAverages.lean`][windows] supplies fixed-window averages. [`GamblingConverse.lean`][converse] proves the converse characterization explained in Section 11.

The classical Agafonov theorem and its internal positive-lower-density proof remain in place. The new general theorem has not become a dependency in the proofs of these premises. In particular, the argument does not use Kamae–Weiss itself to prove the gambling characterization it invokes.

# 14 What verified means here

## 14.1 Acceptance evidence

The pinned [acceptance record][receipt] reports a complete build of 39 project modules, with 224 declarations included in the axiom audit. The new main theorem's transitive axiom dependencies are only

$$\texttt{propext},\qquad\texttt{Classical.choice},\qquad\texttt{Quot.sound}.$$

These are propositional extensionality, classical choice, and the principle identifying quotient representatives related by the quotient relation. They are standard logical foundations in the Lean/Mathlib environment used here. The report contains no additional project mathematical axioms or unproved placeholders. The build results, expanded theorem types, source fingerprints, and integrity checks can be inspected in the verification directory.

This is a kernel-checking result for a specific version. It depends on the Lean kernel, foundational logic, and pinned dependency versions; it does not mean “entirely axiom-free” outside a formal system. The receipt records Lean `v4.31.0-rc2` and a fixed Mathlib commit. Reproduction should use the versions locked by the repository.

## 14.2 Classical mathematics and computable implementations

The theorem permits an arbitrary predicate $S:A^*\to\mathrm{Prop}$. It does not require decidability, recursiveness, or a supplied program. Accordingly, `languageSelector` and `residualSelector` use classical constructions, and selecting finitely many quotient representatives may also use choice.

What has been proved is a theorem of classical mathematics: the stated mathematical hypotheses imply preservation of normality. It does not automatically supply

- a program computing membership in an arbitrary $S$
- an algorithm deciding whether a given rule has finitely many accepting residual classes
- an algorithm extracting an effective density constant and convergence rate from an abstract proof of properness
- a general decidable test for normality

If a concrete rule is given by executable transitions and a decidable selection condition, its action on finite words is of course computable. That additional fact must come from the concrete representation, not from the general existence theorem.

## 14.3 What has not been completed as a byproduct

The completed work is the general preservation theorem and its interface to the original binary statement. Additional parts of the paper and other research directions require their own checks:

- the 1975 paper's additional partial-sum examples, Lemma 2, non-regular examples, counterexamples, and original proof route
- extension to nonuniform positive Bernoulli weights; a broader formulation mentioned in the original cannot simply be treated as the current uniform Lean theorem
- a complete page-by-page review of the historical English translation and a newly reviewed full translation
- later research on `arXiv:2509.22912v2` and multihead models; these are separate from the single-input-head, pre-read selection model checked in this tutorial, so the current theorem cannot be transferred to them unconditionally

The examples and explanations in this tutorial are also separate from a line-by-line formalization of the original. Keeping these distinctions visible tells us whether a question calls for reading a proof, checking a model, or opening a new formalization target.

# 15 Questions to check your understanding

1. Why does substituting the empty continuation show only that right-equivalent words either both belong to $S$ or both lie outside it, rather than prove the converse?
2. In the rule “select the next symbol when the previous symbol is $1$,” why do long zero runs not destroy properness?
3. If a gambler merely uses finitely many multiplier vectors, why might the finite sum in (16) fail to include all subsequent dynamics?
4. If $k$ in (24) were replaced directly by $n$, would the boundary error still tend to zero after division by $kn$? Why does the actual proof not take this route?
5. When the output gambler's capital is below $1$, so its logarithm is negative, which step in Section 10.3 still ensures the correct inequality direction?
6. If output were merely infinite and properness were absent, at which specific inequality would the proof first fail?
7. Why can the original $\sigma_U(W)$ not be read as “the proportion of $U$ occupied by $W$”?

These questions test seven common points of failure: future behavior, gaps versus density, finiteness of actual states, order of limits, signed growth rates, rescaling time, and the meaning of cutoff subsequences. Answering them individually gives a firm grasp of the theorem and the structure of this proof.

# Sources and further reading

- Teturo Kamae and Benjamin Weiss, *Normal Numbers and Selection Rules*, Israel Journal of Mathematics 21 (1975), 101–110. The main definitions are on page 101 and the main theorem on page 102; [unchanged original in the pinned repository][paper]
- [Pinned commit for the general preservation theorem][commit] and [detailed acceptance record][receipt]
- [Implementation proof notes][proofnote], for checking the derivations in this tutorial against the implementation
- [Notes on the original notation][notation] and [issues in the earlier proof draft and the replacement argument][draftaudit]
- C. P. Schnorr and H. Stimm, *Endliche Automaten und Zufallsfolgen*, Acta Informatica 1 (1972), 345–359; [DOI](https://doi.org/10.1007/BF00289514). See the [review record][translation] for the scope of the existing English translation and terminology notes

[commit]: https://github.com/xiangyazi24/agafonov/commit/ae2a38da25ebf297e678ef51d6df1da079688c93
[receipt]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/verification/kamae-weiss-acceptance.json
[paper]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/sources/originals/kamae-weiss-1975.pdf
[translation]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/docs/translation-review.md
[target]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/Target.lean
[selector]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/Selector.lean
[stream]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/Stream.lean
[kwtarget]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/KamaeWeissTarget.lean
[residual]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/ResidualClasses.lean
[times]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/ProperTimes.lean
[sourcebridge]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/KamaeWeissSource.lean
[betting]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/FiniteBetting.lean
[selected]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/FiniteSelectedStates.lean
[theorem]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/KamaeWeissTheorem.lean
[gambler]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/PositiveGambler.lean
[windows]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/WindowAverages.lean
[converse]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/Agafonov/GamblingConverse.lean
[proofnote]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/docs/kamae-weiss-proof.md
[notation]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/docs/kamae-notation-notes.md
[draftaudit]: https://github.com/xiangyazi24/agafonov/blob/ae2a38da25ebf297e678ef51d6df1da079688c93/docs/kamae-draft-audit.md
