# Statements and proof outline

## 1. Statements verified in Lean

For finite $X\subset\mathbb R$, put
$$
 d(X)=\max\{|B|: B\subseteq X,\ (U\mapsto\textstyle\sum_{u\in U}u)
       \text{ is injective on }\mathcal P(B)\},\qquad
 f(n)=\min_{|X|=n}d(X).
$$
The empty subset has sum zero. Equivalently a dissociated family has no nonzero relation with coefficients in $\{-1,0,1\}$, by subtracting two subset sums and cancelling the intersection. We call a relation **balanced** when its coefficients sum to zero. Throughout,
$$
 L=\log_2 n,\qquad J=\log_2 L,\qquad K=\log_2 J,\qquad
 \ell=\lfloor L\rfloor .
$$
Real iterates are used only in their stated ranges. In the integer expressions $j=\operatorname{Nat.log}_2\ell$, $a=\operatorname{Nat.log}_2j$. For a positive integer argument `Nat.log 2` returns the **base-two floor logarithm**.

**Theorem 1 (uniform selection).** For every fixed $m\in\mathbb N$, for all sufficiently large $n$, every $n$-element real set $X$ contains a dissociated set of exactly $\ell+m$ elements. A sufficient condition is
$$
 \ell+m\ \ge\ \operatorname{level}(m+1),\qquad
 \operatorname{level}(u)=u+2+2\cdot 2^{3(u+53+4\lfloor\log_2u\rfloor)}\quad(u\ge1).
$$
At $m=0$, $\operatorname{level}(1)=2^{163}+3$. The floor bound follows at every $n\ge2^{2^{163}+3}$, as checked in [Verification.lean](Verification.lean). The finite implication holds over any rational vector space. If $\ell\ge 2^{164}$, one may instead prescribe the variable gain
$$
 g(n)=\max\{0,\lfloor j/3\rfloor-56-4a\}
$$
and obtain exactly $\ell+g(n)$ elements. See [Real.lean](Astra963/Real.lean), `large`, `erdos963_plus`, `erdos963_eventually` and `erdos963_rate`.

**Theorem 2 (extremal function).** For $\ell\ge2^{164}$,
$$
 L+\tfrac13 J-4K-60\ \le f(n)\ \le L+\tfrac12 J+4 .
$$
For every real $\varepsilon>0$, eventually
$$
 L+(\tfrac13-\varepsilon)J\ \le f(n)\ \le L+(\tfrac12+\varepsilon)J.
$$
In particular $f(n)-L\to+\infty$ and $f(n)\sim L$. This bounds the liminf and limsup of $(f(n)-L)/J$. The existence or value of its limit is undetermined. See [Estimate.lean](Astra963/Estimate.lean) and [Upper.lean](Astra963/Upper.lean).

**Theorem 3 (recursive lower bound).** For $\ell\ge256$, both inequalities hold simultaneously,
$$
 \begin{aligned}
 f(n)&\ge L+\tfrac13J-K-102,\\
 f(n)&\ge L+\tfrac13J-\tfrac23K-\log_2 K-125.
 \end{aligned}
$$
The $2/3$ multiplies a **subtracted third logarithm**. The second logarithm still has coefficient $1/3$. The hypotheses specify where the displayed inequalities hold. They do not imply a positive gain at the start of the range. For arbitrary depth $b\ge0$ and every $n\in\mathbb N$, with $h=f(n)+1$, the integer bound is
$$
 2^{\operatorname{saving}(b,h)}n
       \le 2\operatorname{overhead}(b,h)2^h .
$$
See [Sharp.lean](Astra963/Sharp.lean) and [Recurrence.lean](Astra963/Recurrence.lean). The exact functions are defined in [Recurrence.lean](Astra963/Recurrence.lean).

**Theorem 4 (all input sizes).** For every $n\ge1$,
$$
                     \lfloor\log_2 n\rfloor\le f(n)+3.
$$
More precisely, every finite real set $X$ has a dissociated subset of size exactly $\max(0,\ell-3)$. This includes $n=0$ with Lean's convention for `Nat.log`. For a finite set $P$ of **positive** reals the sharper assertion is $|P|<8\cdot2^{d(P)}$. Equivalently, at least $8\cdot2^d$ positive inputs force a dissociated $(d+1)$-subset. See [Three.lean](Astra963/Three.lean), `erdos963_three`, `erdos963_three_witness` and `erdos963_positive`. The general witness statement extends to vector spaces over the rationals by `three_in_space`.

**Fidelity to [Erdős #963](https://www.erdosproblems.com/963).** The [pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/ErdosProblems/963.lean) uses the same extremum, as proved by `Verification.f_eq` in [Verification.lean](Verification.lean). The local definition quantifies over `Finset ℝ`, so elements are distinct, may have either sign and may include zero. There are no multiplicities or positivity, integrality, or separation assumptions. Every subset, including the empty one, participates in the sum test. Thinning preserves dissociation, so exact size and a lower bound on size are equivalent here. Part (i), interpreted as leading asymptotic equivalence, has answer $\log_2 n$. Part (ii) has the quantifiers `∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n`. Theorem 1 at $m=0$ gives that conclusion for **all sufficiently large** $n$, with one threshold independent of $X$. Theorem 4 removes the size cutoff at the cost of three elements. Removing both the cutoff and this loss remains unresolved. The local name $d(X)$ is mathematical notation. Lean defines `f` directly.

<a id="proof"></a>

## 2. Proof outline

### 2.1. Reduce the finite input without losing the witness

In a rational vector space a linear functional can avoid zero on any finite set of nonzero vectors. One can add a scalar multiple of a functional nonzero on the next vector, avoiding finitely many forbidden scalars. Apply this to the nonzero differences of input elements and clear denominators. The resulting integer image is injective on the input. Discard zero and take the more numerous sign, negating the functional if necessary. We obtain a positive integer set $P$ with $n\le2|P|+1$. A relation among chosen preimages implies the same relation among their images. Thus dissociation in the image suffices. For $\ell\ge1$ the even number $2^\ell$ is at most $2|P|$. This explains the parameter $m+1$ in Theorem 1. See [Real.lean](Astra963/Real.lean), `nat_model` and `pull_back`.

### 2.2. Balanced residues with a cube-root saving

For integers $D\ge2,\ r\ge D^3$, `good_of_cube` supplies $q\ge1$ and $r$ labels $0\le c_i<q$ with $Dq\le2\cdot 2^r$ and
$$
 e_i\in\{-1,0,1\},\quad \sum e_i=0,\quad
 \sum e_i c_i\equiv0\pmod q \quad\Longrightarrow\quad e=0. \tag{1}
$$
This is the useful intermediate object from the interval construction. The local proof proceeds by averaging.

Number slots from 1 in this description. Start with $(m,0,\ldots)$. At edge $i$ replace the two adjacent values $a,b$ by two copies of $(a+b+e_j)/2$ at step $j$. Successive edges differ by one and the last edge is 1. After $s$ steps, $2^s$ times the first entry is $qm+\sum_j w_j e_j$, with $q>0$ given by starting at unit mass without perturbations. Set $c_j=w_j\bmod q$.

For a congruence in (1) choose $m$ making the final value zero, reversing signs if needed for $m\ge0$. A first nonintegral division would give the two newest entries denominator 2. Exactly one enters the next division, so the largest reduced denominator doubles at each subsequent step and reaches slot 1. Thus every division is integral. The new integer is between its two predecessors, so the entries stay nonnegative and nonincreasing. Final first entry zero makes all entries zero. Total mass is $m+\sum e_j=m$, so $m=0$. Starting at zero, integrality forces every $e_j=0$.

For the size estimate, with initial unit mass each step changes just one prefix sum $U_i$ to $(U_{i-1}+U_{i+1})/2$. Use the majorant $T_v(i)=1-(1-i/v)_+^2$, where $x_+=\max(x,0)$. One step gives the bound for $v=2$. Starting at edge 1, traverse edges $2,\ldots,v,\ldots,1$ a total of $v+2$ times. The majorant after $j$ traversals interpolates linearly from $T_v$ to $T_{v+1}$ at fraction $j/(v+2)$. Indeed, at each visited index both profiles exceed their neighbors' mean by at least $1/(2(v+1)^2)$, and $T_v-T_{v+1}\le1/(2v+1)\le(v+2)/(2(v+1)^2)$. Each traversal therefore pays for one interpolation step. The cost $2(v-1)(v+2)\le(v+1)^3-v^3$ gives length $s\le D^3$ and $q/2^s=U_1\le 2/D$. Doubling the modulus and old labels and adjoining 1 pads to exactly $r$ by parity. See [Steps](Astra963/Steps.lean), [Residues](Astra963/Residues.lean), [Averages](Astra963/Averages.lean), [Ladder](Astra963/Ladder.lean), [Profiles](Astra963/Profiles.lean) and [Moduli](Astra963/Moduli.lean).

### 2.3. The key transfer

Write $h=t+r$ and $Q=(t+1)q$. There are $t$ lower choices $x_i\le z$ and $r$ upper choices satisfying $4r|y_j-z|\le z$, where all labels are positive and $z>0$. Suppose we attach integer representatives $b$ to the choices so that every ternary relation on their actual values also holds on the representatives. Prescribe
$$
 b(x_i)\equiv0\pmod Q,\qquad b(y_j)\equiv(t+1)c_j+1\pmod Q .
$$
If $e,d$ are the two groups of coefficients, the original relation gives
$$
 z\left|\sum_jd_j\right|
 \le\left|\sum_i e_i x_i\right|+
     \left|\sum_jd_j(y_j-z)\right|\le tz+z/4.
$$
Thus the integer $\sum_jd_j$ has absolute value at most $t$. The representative relation reduced modulo $t+1$ forces this sum to be zero. Reduction modulo $Q$ and division by $t+1$ now give (1), so $d=0$. Both relations remain on the lower group, with its representatives divided by $Q$. A certificate for that group finishes the proof. This is [Certificates.lean](Astra963/Certificates.lean), `imbalance`, `peel` and `Admissible.combine`.

The main cost is $Q$, of order at most $(t+1)2^r/r^{1/3}$. The smaller group has size $t$ of order $\log h$. Its binary size $2^t$ can accommodate the polynomial cost of finding all $r$ residues simultaneously. This is why a cube-root saving can survive the transfer to an arbitrary set.

### 2.4. First proof using a common center

For Theorems 1 and 2 use nested pools $T\subseteq S$, narrow at relative widths $1/(4r)$ and $1/(4t)$, respectively, about any $z\in T$. Every ternary relation on the selected inputs is balanced in total, since the combined errors from $z$ have absolute sum at most $z/2$. Hence a single affine map $x\mapsto ux+v$ over a prime field preserves it. Choose a prime $p$ larger than the labels and the requisite periods. Demand representatives below $p/(4t)$ on the first pool and $p/(4r)$ on the second. No nonzero multiple of $p$ is possible in the resulting relation.

For independent uniform $u,v$, distinct inputs have pairwise independent images. The variance of a hit count is at most its mean. The second moment and a union bound secure at least $2^t$ hits in the zero class modulo $Q$ and one hit for each prescribed upper residue, under the two size hypotheses of `transfer` in the source. Among the first hits select $t$ affinely dissociated labels. To see this selection, split at the first binary digit on which the inputs differ. Recurse in the larger half and add a point from the other half. In a balanced relation the common lower digits cancel, and parity forces the extra coefficient to be zero. After §2.3 eliminates the upper coefficients, balance and affine dissociation eliminate the rest. See [Selection](Astra963/Selection.lean), [Sample](Astra963/Sample.lean) and [Transfer](Astra963/Transfer.lean).

Let $u=\max P$. If $P$ has no dissociated $h$-set, its part $\{x:hx\le u\}$ has no dissociated $(h-1)$-set, since the sum of any $h-1$ such labels is below $u$. The remaining part $U$ lies in $(u/h,u]$. Split it into dyadic intervals, then into the narrow pools above. With $k=\lfloor(\log_2 h)/3\rfloor-1\ge6,\ t=12(k+2),\ r=h-t,\ D=2^k$, the resulting bound in `top_bound` is
$$
 2^k |U|\le 2^{24}(k+2)^4\,2^h.
$$
For $h\ge\operatorname{cut}(v)$ the right-hand estimate yields $2^{v+2}|U|\le2^h$. Iterating the split, using the elementary ternary span estimate at the base, gives
$$
 2^{v+1}|P|\le2^h+2^{v+1}3^{\operatorname{cut}(v)}. \tag{2}
$$
For $h\ge\operatorname{level}(v)$ the last summand is strictly less than $2^h$. Thus $2^v|P|\ge2^h$ suffices for rank $h$. Take $h=\ell+m,\ v=m+1$, use §2.1 and then `rate_condition` for the variable gain. See [Scales.lean](Astra963/Scales.lean) and [Real.lean](Astra963/Real.lean).

### 2.5. A simultaneous selection lemma without a balance assumption

The stronger proof of Theorem 3 uses `sample_lists`. Given finite pools $S_i$ of positive integers, $s_i>0$ integral and residues $0\le c_i<L_i$, assume
$$
 |S_i|\ge65536L_i s_i^{12},\qquad \sum_i1/s_i<1.
$$
There exist $x_i\in S_i$ and $b_i\equiv c_i\bmod L_i$ such that every ternary relation on the $x_i$ holds, coefficient for coefficient, on the $b_i$. Pools may overlap. Distinctness follows when the two families admit no common nonzero relation.

Here are the sampling and error estimates. Take $P_0$ a common multiple of all $s_ix$ with $x\in S_i$, for instance their product. Choose three independent uniform multipliers modulo $P_0$. Retain $x$ in pool $i$ only if all three least residues $z_1,z_2,z_3$ are below $P_0/s_i$. Apply one common uniform linear form over a prime field of order $p>P_0^2+\sum_i s_iL_i$ to the rows $(x,z_1,z_2,z_3)$. Require its representative to lie in
$$
 W_i=\{L_i u+c_i:0\le u<\lfloor p/(s_i L_i)\rfloor\}.
$$
The representatives are below $p/s_i$. The reciprocal budget makes each lifted ternary relation strictly smaller in absolute value than its modulus, first for each preliminary coordinate and then for the final linear form. This proves preservation once all pools have hits.

For a single pool of size $M$, suppress $i$. Its hit indicator at $x$ has mean $\mu=s^{-3}|W|/p$. Distinct nonproportional rows have independent linear-form images. For $x\le y$ put $b=y/\gcd(x,y)$. Shifting a preliminary multiplier by multiples of $P_0/y$ fixes the $y$-residue and runs the $x$-residue over a grid of $b$ points. At most a fraction $1/s+1/b$ meet the interval, and at most $1/b$ can give exact proportionality in that coordinate. The prime bound prevents a nonzero minor from vanishing modulo $p$. Cubing the grid estimates and using the lower bounds on $M$ and $|W|$ gives the precise estimate in `Grid.covariance`,
$$
 \operatorname{Cov}(I_x,I_y)\le
 \mu^2\left(\frac1{4s}+\frac M{8s b^3}\right).
$$
For fixed $y$ at most $b$ positive $x\le y$ have the specified reduced denominator, so $\sum_{x\le y} b^{-3}\le2$. Sum on the two triangles to obtain $\operatorname{Var}(\sum I_x)/(M\mu)^2\le1/s$. A miss costs at least one in squared relative error. The expected sum of those errors over all pools is below one, providing a simultaneous choice. See [Grid](Astra963/Grid.lean), [LiftSample](Astra963/LiftSample.lean), [ListVariance](Astra963/ListVariance.lean) and [Lists](Astra963/Lists.lean).

### 2.6. Recursion and inversion

Call the lists admissible if the only ternary relation common to a choice of actual labels and any representatives of their prescribed congruences is zero. Say $C$ suffices at size $h$ if for every positive integer $A$, any positive input with at least $AC$ labels supplies $h$ admissible lists whose size requirements in §2.5 are multiplied by $A$. At $A=1$ the lemma gives $h$ dissociated labels.

* Initially $C=2^{76}2^h$ suffices. Use the whole input for each $i=0,\ldots,h-1$, prescribe $2^i\bmod 2^{i+1}$, and take $s_i=2^{5+\lfloor(h-1-i)/12\rfloor}$. The reciprocal sum is at most $24/32$. A relation would have a unique term of smallest 2-adic valuation.
* If $C$ suffices at $t$, the cost at $h=t+r$ is at most
$$
 C'=4096QC+2h(4r+1)\,65536Q(2h)^{12}. \tag{3}
$$
Reserve $4096AQC$ of the smallest labels. In the rest, either a dyadic interval contains $(4r+1)N$ points, $N=A\,65536Q(2h)^{12}$, or one can form $h$ ordered pools with consecutive pools separated by a factor greater than two. In the latter case every choice is dissociated by the largest term. In the former, subdivide to obtain $N$ upper labels narrow enough for §2.3. Multiply all lower moduli and residues by $Q$, double their $s_i$ and give the upper lists $s=2h$. The factor $4096=2^{12}$ pays for the doubling, and the reciprocal sum remains below one. Section 2.3 proves admissibility.
* Write $k=\lfloor(\log_2 h)/3\rfloor$. When $k\ge7$, use $t=48(k+1)$ and $D=2^{k-1}$ in §2.2. Then $D^3\le r$ and $2^kq\le4\cdot2^r$. If $2^u C\le B\,2^t,\ u\le k,\ B\ge1$, (3) gives $2^{k+u} C'\le 2^{20}(k+1)B\,2^h$. Indeed the second term after factoring out $Q$ is at most $2^{32}h^{14}$, and $2^u2^{32}h^{14}\le2^t$. For smaller $k$ the binary start absorbs the step. The next tier is at most $k/2$, so the later savings sum to at most $k$.

This proves `Rec.capacity` by induction on depth. For $h=f(n)+1$, if $n\ge2C$ then §2.1 would give $|P|\ge C$ for every input, contradicting $h>f(n)$. Thus $n<2C$, yielding the recursion in Theorem 3. See [Binary](Astra963/Binary.lean), [Pools](Astra963/Pools.lean), [Certificates](Astra963/Certificates.lean) and [Recurrence](Astra963/Recurrence.lean).

To invert it, depth zero gives $\ell\le f(n)+78$ for $n\ge1$. Together with the upper bound below this places $h$ between $\ell/2$ and $2\ell$ for $\ell\ge256$. The first two depths, with the binary estimate when the first tier is small, yield
$$
 3\ell+j\le 3f(n)+3a+300,\qquad
 3\ell+j\le 3f(n)+2a+3\operatorname{Nat.log}_2 a+368.
$$
Use $L<\ell+1,\ J<j+2,\ a\le K$ to obtain Theorem 3. The second iteration recovers approximately $K/3$ at the expense of the fourth logarithm. See [Sharp.lean](Astra963/Sharp.lean), `log_scale` through `f_iterated`.

### 2.7. The upper bound

Use the real image of $\{0,\ldots,n-1\}$ and choose a dissociated subset of size $k=f(n)$. A uniformly chosen subset sum has variance $\sum x_i^2/4\le kn^2/4$. Its $2^k$ equiprobable integer values are distinct. Their variance is at least $(4^k-1)/12$, since in sorted order each pairwise distance is at least the difference of its indices, with equality for consecutive integers. Thus $4^{f(n)}\le3 f(n)n^2+1$. [Upper.lean](Astra963/Upper.lean) derives $2f(n)\le2\ell+j+8$ for $n\ge2$. Combining this with the gain in Theorem 1 and the floor bounds proves the explicit estimate in Theorem 2. Since $K=o(J)$ and $J=o(L)$, the asymptotic conclusions follow. See [Estimate.lean](Astra963/Estimate.lean).

<a id="all-sizes"></a>

### 2.8. A loss of at most three at every size

Lean names here belong to `Astra963.Near` unless otherwise indicated. In this argument $n$ denotes the retained positive integer input size, $L$ a list modulus and $J$ a mesh size. The formal proof of Theorem 4 uses two successive roundings, a variance calculation grouped by divisors, and rational numerical certificates.

**Descent.** The positive integer claim is that $8\cdot 2^d$ labels suffice for $d+1$ dissociated labels. The case $d=0$ is immediate. Retain exactly $n=8\cdot 2^d$ inputs. For each integer $p\ge 2$, either divide out a common factor $p$ and descend on the maximum label, or take a nonmultiple. Any dissociated selection among the multiples extends by this nonmultiple, by reduction modulo $p$. Thus, by induction on $d$, a counterexample can be taken with **fewer than half the labels divisible by each $p\ge2$**. See [NearRank](Astra963/NearRank.lean), `select_all`.

**The first 41 ranks.** A set with balanced-relation rank at most $d$ has size at most $2^{d-1}$, and at most $7\cdot2^{d-4}$ for $d\ge4$. Indeed at the first binary digit where the labels differ, an affinely dissociated selection on one side extends by any label from the other side. In a balanced relation one can subtract a common label from all the inputs. The single term on the opposite side then has the unique lowest power of two. This gives doubling from the one-point base or the eight-point lemma. For the latter, any five ordered labels failing affine dissociation have two equal outer gaps on some four of them. The five possible equalities are `Clash`. On eight ordered points the disjunctions for 18 specified five-subsets already imply a contradiction by linear integer arithmetic. The entire case split appears in [NearEight](Astra963/NearEight.lean), with the five-point test in [NearAffine](Astra963/NearAffine.lean) and induction in [NearBinary](Astra963/NearBinary.lean).

Change signs to put all odd inputs in $1\bmod 4$. Within one class of odd labels modulo $2^k>d+1$, a ternary zero relation of length at most $d+1$ is balanced, by cancelling the odd residue. For $d\le30$, the eight classes modulo 32 thus contribute at most $8\cdot2^{d-1}$. For $31\le d\le41$, split each class into two modulo 64. If the larger child exceeds $2^{d-2}$, it contains $d$ dissociated labels. Every element of the other child must be their ternary sum, since otherwise it could be adjoined. Its coefficient sum is $33\bmod64$, hence has absolute value at least 31. Give a coefficient word $e$ weight $5^{d+\sum e_i}+5^{d-\sum e_i}$. The total weight over all words is $2\cdot31^d$. On these eleven ranks,
$$
 2\cdot31^d\le 2^{d-4}5^{d+31}.
$$
Consequently the smaller child has at most $2^{d-4}$ elements and the larger at most $7\cdot2^{d-4}$. Again the odd part accounts for at most half the set, contradicting descent. See [NearCharge](Astra963/NearCharge.lean) and [NearCells](Astra963/NearCells.lean).

**Candidates for $d\ge42$.** Write $M=2^{d-2}$. For each $H=2^i$ with $0\le i<d-2$, use an early list with $L=2H$, requiring odd $k$. The last list has $H=L=M$, allowing every integer $k$. Write $m=Hk$. For each $x$ in the input, use candidates $(x,q,k)$ with integers $q,k$, satisfying $\gcd(x,q,k)=1$. At cost $h\in[0,1)$, require
$$
 ux-h<q\le ux+h,\qquad tx+vq-\beta h<m\le tx+vq+\beta h.
$$
Here $0<\beta\le1$ is constant for the list. Each $x$ has at most two first roundings and each pair $(x,q)$ at most one second rounding in this list. Count candidates by $Z(h)$. [NearHits](Astra963/NearHits.lean) and [NearPool](Astra963/NearPool.lean) specify the half-open intervals, the sieve and the identification of the count with a finite cardinality.

Average first over $(t,v)\in\mathbb R^2$, then over $u\in\mathbb R$, using normalized positive translation-invariant means on bounded functions. For finitely many shifts successively average over $0,\ldots,N-1$ multiples of each shift. A previously established shift error is preserved, and each new shift changes the average by at most $2\|f\|_\infty/N$. A common ultrafilter limit as the finite set grows and $N\to\infty$ gives the required mean. The linear extension in [NearMean](Astra963/NearMean.lean) is used for algebraic identities. Positivity and shift invariance are invoked only with boundedness proofs.

For $W(r,z)=\lfloor z+r\rfloor-\lfloor z-r\rfloor$, the fractional parts cancel in the mean if a shift advances the phase by $2r$ modulo one. This remains true after multiplying by any bounded function fixed by the shift. If only steps $k/b$ are available, enlarge the length $2r$ to $\lceil 2rb\rceil/b$. For a nonnegative second factor the resulting upper estimate uses $2r+1/b$. Bézout's identity supplies these shifts for two frequencies $x,y$ with $b=y/\gcd(x,y)$. For any set $T$ of at most $n$ positive integers and fixed $y$, at most $b$ labels $x\le y$ can have this denominator. Sum separately over $b\le\sqrt n$ and $b>\sqrt n$, then over both orderings, to get
$$
 \sum_{x,y\in T}\frac{\gcd(x,y)}{\max(x,y)}\le 4|T|\sqrt n .
$$
See [NearWindow](Astra963/NearWindow.lean), `av_window`, `av_W_mul_le` and [NearDen](Astra963/NearDen.lean), `phase_step`, `sum_link`.


**Mean and variance.** Let $A$ be the squarefree product of the primes dividing at least one input, omitting 2 in the early lists. Put
$$
 B=\sum_{x\in S}\prod_{p\mid\gcd(A,x)}(1-p^{-2}),\qquad
 \alpha=\begin{cases}0.898&\text{early},\\0.773&\text{last}.\end{cases}
$$
The product is bounded below by one minus the sum of $p^{-2}$ over the primes involved. Fewer than half the inputs are divisible by any one prime. The sum over odd primes is at most $0.204$, by the kernel computation `small_prices` through 500 with a tail bounded by $1/500$. Thus $B\ge\alpha n$. Choose $\beta=\alpha n/B$, which shrinks only the second rounding window. See [NearSieve](Astra963/NearSieve.lean), [NearPrimes](Astra963/NearPrimes.lean) and `rad` in [NearVariance](Astra963/NearVariance.lean).

Set $p=2\beta h/L$. For $e\mid A$ put $S_e=\{x\in S:e\mid x\}$ and $N_{x,e}=W(h/e,xu/e)$. Möbius inversion for the gcd condition gives
$$
 \mathbb E(Z\mid u)=pF(u),\quad
 F=\sum_{e\mid A}\frac{\mu(e)}e\sum_{x\in S_e}N_{x,e},
 \quad \lambda=\mathbb E Z=2hpB=4\alpha n h^2/L.
$$
Indeed $e\mid q$ gives the count $N_{x,e}$, of mean $2h/e$. Requiring $e\mid k$ changes the second spacing from $L$ to $eL$, so its conditional mean is $p/e$. The omitted prime 2 is impossible in an early gcd. The same $\beta$ works for every $h$. See [NearExpected](Astra963/NearExpected.lean).

For each fixed $e$, the common frequency rescaling by $1/e$ preserves the reduced denominators. The shift estimate gives
$$
 \operatorname{Cov}(N_{x,e},N_{y,e})
  \le (2h/e)\frac{\gcd(x,y)}{\max(x,y)}.
$$
This includes $x=y$. The variance of the inner sum is therefore at most $8hn^{3/2}/e$. Taking the triangle inequality for centered second moments **after grouping by $e$** gives
$$
 \operatorname{Var} F
 \le 8hn^{3/2}\left(\sum_{e\mid A} e^{-3/2}\right)^2
 \le 72hn^{3/2}.
$$
The last sum is at most 3 by telescoping $2/\sqrt{e-1}-2/\sqrt e$ for $e\ge2$. This replaces the weighted gcd-sum argument of an earlier handwritten draft, which is not part of this repository. See `var_mix` in [NearMoment](Astra963/NearMoment.lean) and `first_variance` in [NearFirst](Astra963/NearFirst.lean).

To bound $\mathbb E\operatorname{Var}(Z\mid u)$, nonproportional rows $(x,q),(y,q')$ have zero covariance. One can translate $(t,v)$ to advance the first phase by any amount while fixing the second. Diagonal variances cost at most $\lambda$ after averaging. For a proportional pair $x=ga<y=gb$, $\gcd(a,b)=1$, we have $b\mid q'$. At most one $q$ goes with each $q'$, and on average at most $2h/b$ such $q'$ occur. Simultaneous primitive hits require
$$
 1\le |a k_y-b k_x|\le (a+b)\beta h/H.
$$
A zero difference would force $b\mid k_y$, contradicting primitivity. Thus $1/b\le 2p$. Dropping the sieve, the shift estimate bounds the second hit product's mean by $p(p+1/b)\le3p^2$. Summing both orders costs at most $24p^2hn^{3/2}$. See [NearPhase](Astra963/NearPhase.lean), [NearParallel](Astra963/NearParallel.lean), [NearRows](Astra963/NearRows.lean). Adding the two contributions gives, for $h>0$,
$$
 \operatorname{Var} Z\le\lambda+96p^2hn^{3/2}
 \le\lambda+\lambda^2\frac{41}{h\sqrt n},
$$
using $B\ge0.773 n$. This is `moments_Z` in [NearVariance](Astra963/NearVariance.lean).

**Paying for the choices.** On a finite mesh $h=i/J$, $0\le i<J$, use the first price at which a list contains at least $k$ points, with default 1. It equals the mesh average of $\mathbf1_{Z(h)<k}$ by nesting. Each early list costs the first price. Write $c_1,\ldots,c_5$ for the first five prices of the last list.

For sufficiently large positive integer $N$, the linear form $N(Nx+q)+k$ gives distinct positive integers on all last-list candidates of cost at most one, since $x\ge1$ and the other two coordinates range over a finite set. For distinct positive codes $a,b$ only $a+b,|a-b|$ can obstruct a third, so a triple with no ternary zero relation costs at most $c_1+c_2+c_5$ when this is below one. For fixed $a$, three further distinct codes cannot be pairwise obstructed with $a$. Each obstruction means one of the three codes is the sum of the other two, and the three disjunctions contradict positivity and distinctness. Thus $c_1+c_3+c_4$ also suffices when below one. The smaller of the two costs is bounded by their convex combination with weights $4/7,3/7$. The combination is the mesh average of
$$
 w(0),w(1),\ldots=(3,2,10/7,1,4/7,0,\ldots)
$$
evaluated at $Z(h)$. Use instead $w_h(z)=w(z)\mathbf1_{h w(z)<1}$. If there is a first removal at $i/J$, the previous $i$ terms contribute at least one to the average by monotonicity of $w(Z(h))$. Therefore a truncated average below one equals the untruncated one. See [NearPrices](Astra963/NearPrices.lean), [NearTriple](Astra963/NearTriple.lean) and [NearCode](Astra963/NearCode.lean).

**The numerical margin.** Integrate expected costs by taking a common limit along finer finite meshes. For an interval $[l,u)$ the integer indices run from $\lceil Jl\rceil$ to $\lceil Ju\rceil-1$. Elementary lower and upper sums telescope to the usual antiderivatives for powers and the inverse square on the intervals where they are used. See [NearArea](Astra963/NearArea.lean) and [NearPrimitive](Astra963/NearPrimitive.lean). This order of averaging requires only finite sums to commute with the phase means.

For $j=d-42$ put $\eta=(3/4)^j/131072\ge 41/\sqrt n$. Subtract an error allowance $E(h)$ equal to 1 below $2^{-(17+j)}$ and $\eta/h$ elsewhere, once per early list and four times on the last. The residual is nonpositive on the short initial interval. Each remaining dyadic interval contributes at most $\eta$, giving the total error bound
$$
 (44+j)(18+j)\eta<0.007
$$
by induction. See [NearError](Astra963/NearError.lean).

On a subinterval $[l,u)$, suppose $Q(z)=a z(z-1)+bz+c$ majorizes the payment for integer $z\ge0$. If $a>0$, $b^2\le4ac$ and $a\lambda^2$ is bounded by the corresponding error multiplier, the residual expectation is at most $a\lambda^2+b\lambda+c$. Indeed this follows by the second moment estimate, and the discriminant condition covers the initial interval. With $\lambda=Dh^2$, integrate by evaluating
$$
 aD^2h^5/5+bDh^3/3+ch
$$
at the endpoints. The relevant statements are `main_quad` and `segment_bound` in [NearMajorant](Astra963/NearMajorant.lean).

For an early list put $s^2=4\alpha n/L$. In the variable $z'=sh$, use the empty-indicator majorant $(z-k)(z-k-1)/(k(k+1))$ between consecutive breakpoints $\lfloor100\sqrt{k}\rfloor/100$, $k=0,\ldots,16$, with $k$ the right endpoint index. The integral up to 4 is at most $1.292$ in that variable. Above 4 use $(1-z/\lambda)^2$, giving residual at most $1/\lambda$. Thus one list costs at most $1.542/s-1/s^2$ before the error is restored. In reverse list order $s_i^2=128(0.898)2^i$. The bound telescopes below the difference of successive terms of $5.266/s_i-2/s_i^2$, with initial term at most $0.474$.

For the terminal list $D=128(0.773)$. The 26 rational subintervals include the truncation breakpoints $1/3,1/2,7/10$. On each one the certificate checks $Q(z)\ge w_l(z)$ at $0,\ldots,4$ and checks nonnegativity at an integer minimizer. Since $w_h(z)\le w_l(z)$ there, this suffices. Lean checks the integrated bounds in millionths, totaling at most $0.517$. The separate rounded totals are $1{,}291{,}583$ millionths up to 4 in the scaled early-list variable and $516{,}842$ millionths for the entire last list. The [certificate data](Astra963/NearCert.lean) and [their interpretation](Astra963/NearParts.lean) are both Lean declarations. See also [NearTail](Astra963/NearTail.lean) and [NearBudget](Astra963/NearBudget.lean). We obtain
$$
 0.474+0.517+0.007=0.998<1.
$$
If every mesh and every phase choice cost at least one, each finite average and hence the limit would be at least one. Thus a selection exists below budget.

**Return to the input.** For a ternary relation on the chosen $x$'s, the sum of the first errors in absolute value is below one. The integer relation on the $q$'s follows. Repeating this argument yields the relation on $m=Hk$. The least binary valuation removes all early terms, one at a time. The remaining three coefficients vanish by the terminal code property. This also excludes repeated $x$'s. The selection has $d-2+3=d+1$ elements. See [NearRounding](Astra963/NearRounding.lean), [NearSelect](Astra963/NearSelect.lean) and [Three](Astra963/Three.lean).

For arbitrary real $X$, if $\ell\ge4$ then §2.1 provides at least $2^{\ell-1}=8\cdot2^{\ell-4}$ positive integer labels. Taking $d=\ell-4$ gives $\ell-3$ elements. Otherwise use the empty subset. For positive real $P$, first apply §2.1 to $P\cup(-P)$, whose size is $2|P|$, so at least $|P|$ positive integer labels remain. Pull back with the individual signs restored. This proves the positive-real statement with the same constant 8.
