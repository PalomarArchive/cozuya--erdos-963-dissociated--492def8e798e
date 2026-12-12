# Relation to prior work

**The interval result is known.** Write $M(k)$ for the least possible maximum of $k$ distinct positive integers with all subset sums distinct. Then
$$
 d(\{1,\ldots,N\})\ge k\quad\Longleftrightarrow\quad M(k)\le N.
$$
The bound $M(k)\ll 2^k k^{-1/3}$ is the known Erdős #1 construction. Theorem 1.1 in [*Reflected Layers and a Cube-Root Saving for Distinct Subset Sums*](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/pdf/Erdos1b.pdf) gives leading constant $(9/4)^{1/3}+o(1)$. Its Lemma 2.3, Proposition 3.1 and §4 give the modular input. The [#1 wiki record](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0001/claims/2026_09_15_alexeev) describes the formal result in Boris Alexeev's repository and credits GPT-6 Astra. Inverting the interval estimate gives $d([1,N]\cap\mathbb Z)\ge\log_2N+\tfrac13\log_2\log_2N-O(1)$. Specializing Theorem 3 in [PROOF.md](PROOF.md) to the interval retains the iterated-log losses.

The new content relative to the sources checked is the transfer of the positive $J/3$ term to the minimum over arbitrary real sets. The interval construction can write down suitable integers. A given set need not contain them. The key step is to realize the intermediate *balanced* congruences on selected input labels while preserving their relations, then use the factor $t+1$ and the narrow upper pool to force the upper coefficients to balance separately ([proof outline, §2.3](PROOF.md#23-the-key-transfer)). The short residual group absorbs the cost of the prescribed residues. In the recursive version the simultaneous list lemma permits different moduli and no balance assumption on the whole relation. This lets one repeat the construction inside that group. Random modular dilation, the leading asymptotic and the variance upper bound all have precedents. This comparison makes no exhaustive priority claim.

**Forum.** This review compared the forum discussion with the [wiki discussion record](https://erdosproblems.ai/wiki/library/additive_combinatorics/erdos_problems_2026_problem_963_discussion).

* [KoishiChan's post 2027](https://www.erdosproblems.com/forum/thread/963#post-2027), 5 December 2025, claims a lower bound $(1-o(1))L$ via modular dilation, second moments for progression cells and recursion on a zero residue class. Posts 2033 and 2046 discuss an endpoint error and correction. Bloom's post 3664 is favorable and requests a writeup. This review records the argument as a forum claim. Even accepting it, the estimate allows an unbounded deficit from $L$. The present result guarantees a diverging surplus.

**Wiki.** The [#963 page](https://erdosproblems.ai/wiki/problems/number_theory/E0963), [Plasma AI claim](https://erdosproblems.ai/wiki/problems/number_theory/E0963/claims/2026_10_19_plasma_ai) and [proof sketch](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch) distinguish the following results. The designations here report the wiki's assessments.

| Earlier statement | Reported standing | Comparison |
|---|---|---|
| L22, $f(n)\ge L-\log_2(L+1)$ for $n\ge1$ | Tier 2, Lean and statement audit | With the classical interval upper bound this already gives $f(n)\sim L$. Theorem 4 in [PROOF.md](PROOF.md) gives a constant loss at every size. Both estimates can be used at small sizes. |
| L213, $f(n)>L-K-4$ for $n\ge2^{16}$ | Tier 0, written proof using L212 and dyadic decomposition | Theorem 4 improves this throughout the stated range since $\ell-3>L-4$ and $K>0$ there. Theorem 3 adds a positive second-order term asymptotically. |

The wiki also records the classical upper coefficient $1/2$, for example via Dubroff, Fox and Xu. The local variance proof makes the upper estimate self-contained. The wiki lists the all-size question as open. The local Lean development proves its bounds from the pins in [TOOLCHAIN.json](TOOLCHAIN.json).
