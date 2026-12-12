# Second-order lower bound for dissociated subsets of arbitrary real sets

**Problem** [Erdős 963](https://erdosproblems.ai/wiki/problems/number_theory/E0963)  
**Claimant** Chris Ozols  
**Contribution** Partial result for the full problem. Second-order bounds, a diverging surplus over $\log_2 n$, an eventual floor bound and a loss of at most three at every size.

For each finite real set $A$, let its dissociated rank be the largest size of a subset whose subset sums are all distinct. Let $f(n)$ be the minimum of this rank over real sets of size $n$. With $L=\log_2 n$ and $J=\log_2 L$, for each $\varepsilon>0$ and all sufficiently large $n$,
$$
L+(1/3-\varepsilon)J\le f(n)\le L+(1/2+\varepsilon)J.
$$
Consequently $f(n)\sim L$ and $f(n)-L\to+\infty$. The floor bound $f(n)\ge\lfloor L\rfloor$ holds for every $n\ge 2^{2^{163}+3}$. Also $f(n)\ge\lfloor L\rfloor-3$ for every positive integer $n$, allowing negative entries and zero in the input. A finite positive real set $P$ of dissociated rank $d(P)$ satisfies $|P|<8\cdot 2^{d(P)}$. The exact floor bound for all positive integers remains open.

**Relation to earlier work.** The leading asymptotic $f(n)\sim L$ already follows from the wiki's L22 lower bound with the classical upper bound. It is recovered here and is not claimed as new. The cube-root saving on initial integer intervals is known from Erdős #1. This work transfers the second-order lower coefficient to arbitrary real sets. A finite rational linear projection preserves the relations needed for pullback. A modular selection lemma prescribes balanced residues on part of the chosen set, and an extra congruence forces the coefficients on that part to balance separately. The upper bound uses a variance comparison on distinct integer subset sums. [Erdős #1 claim record](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0001/claims/2026_09_15_alexeev)

**Formalization.** The exact statements use the Formal Conjectures extremal function, with a proved equality to the internal definition. The Lean declarations are `Verification.erdos963_second`, `Verification.erdos963_difference`, `Verification.erdos963_floor`, `Verification.erdos963_asymptotic`, and `Verification.erdos963_three`. The audited axiom set consists of `propext`, `Classical.choice`, and `Quot.sound`. Proof artifact permalink pending release.

**Credit.** Chris Ozols directed the work. GPT-6.3 Astra produced the mathematics and Lean. The modular construction used in the proof comes from Boris Alexeev’s repository and is credited to GPT-6 Astra.
