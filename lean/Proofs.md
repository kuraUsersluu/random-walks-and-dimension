# Lean proofs and their relation to the papers

[Reproducing the checks](#reproducing-the-checks) · [Reading guide](../pdf/guide.pdf) · [Articles by subject](../Contents.md) · [Questions in the literature](../Questions.md)

The Lean project covers selected results. The proofs for the integers construct a transition kernel and give the exact range of return probabilities. Several later results have extra hypotheses in Lean. For example, the realization of the exponent region uses two input families whose constructions are proved in the papers.

The result column links to the descriptions and the middle column links to the code. The names below omit the prefix `RandomWalks.`. Paper references link to the TeX source containing the statement. Each proof is described at the level of its Lean hypotheses. In particular, convergence of a ratio along admissible times, a numerical estimate on the middle of a bridge, and a limit law for a path can require different arguments.

| Result | Entry point | Scope |
| --- | --- | --- |
| [Exact returns on the integers](#exact-returns-on-the-integers) | [PowerReturns](RandomWalks/PowerReturns.lean), [LogarithmicReturns](RandomWalks/LogarithmicReturns.lean), [IntegerRange](RandomWalks/IntegerRange.lean) | Symmetric convolution laws on the integers, including infinite support |
| [Return at spectral dimension two](#the-spectral-dimension-test) | [DimensionKernel](RandomWalks/DimensionKernel.lean) | Two-sided logarithmic return profile |
| [Return on weighted graphs](#two-paths-between-successive-hubs) | [RingGraph](RandomWalks/RingGraph.lean), [GraphMinimum](RandomWalks/GraphMinimum.lean) | A family of weighted graphs and the [regular-tree minimum](#the-minimum-on-regular-graphs) |
| [Renewal bridges](#renewal-bridges) | [LocalCriterion](RandomWalks/LocalCriterion.lean) | Fixed length, monotonicity assumptions |
| [Point probability on a bridge](#point-probabilities-on-finite-bridges) | [FiniteMatrix](RandomWalks/FiniteMatrix.lean) | Finite matrices, even length, binomial tails |
| [Decay of return probabilities](#diagonal-powers) | [CountingKernel](RandomWalks/CountingKernel.lean) | Diagonal powers and the case $\rho<1$ |
| [Characterization of the first-return limit](#the-first-return-limit) | [FirstWalk](RandomWalks/FirstWalk.lean), [FullWalk](RandomWalks/FullWalk.lean), [TiltWalk](RandomWalks/TiltWalk.lean) | Transient symmetric transitive walks |
| [First-return limit and midpoint estimate](#norm-below-one) | [IntervalWalk](RandomWalks/IntervalWalk.lean), [RecordWalk](RandomWalks/RecordWalk.lean) | $\rho<1$, arbitrary row support |
| [First-return limit at unit norm](#unit-norm) | [UnitWalk](RandomWalks/UnitWalk.lean) | Transient symmetric transitive walks with finite row support satisfying `UnitAlternative` |
| [Stopping and spectral dimension](#stopping-with-a-cap-on-the-terminal-law) | [WeightedOptimal](RandomWalks/WeightedOptimal.lean), [WeightedDimension](RandomWalks/WeightedDimension.lean) | Locally finite reversible walks, necessary bounds |
| [Critical logarithmic bounds](#sharp-logarithmic-estimates-at-linear-cost) | [WeightedLinear](RandomWalks/WeightedLinear.lean) | Stopping cost comparable to volume |
| [Information from the first increment](#information-and-the-largest-atom) | [ObservationBound](RandomWalks/ObservationBound.lean), [FiniteInformation](RandomWalks/FiniteInformation.lean) | Finitely supported laws on arbitrary groups |
| [Prefix and harmonic functions](#mean-convergence-and-bounded-harmonic-functions) | [PrefixTV](RandomWalks/PrefixTV.lean), [HarmonicLaw](RandomWalks/HarmonicLaw.lean) | Mean total variation and the Liouville property |
| [Finite fields and entropy](#random-direct-sums-and-entropy) | [FieldProbability](RandomWalks/FieldProbability.lean), [FieldGrowth](RandomWalks/FieldGrowth.lean) | Random direct sums, ranks and entropy of mixtures |
| [Shears on a finite plane](#shears-over-a-finite-field) | [ShearProbability](RandomWalks/ShearProbability.lean), [ShearSelect](RandomWalks/ShearSelect.lean) | Choice of parameters from a row rank estimate |
| [Endpoint, maximum and median](#word-distance-and-the-maximum-along-a-path) | [WalkQuantiles](RandomWalks/WalkQuantiles.lean) | Finitely supported symmetric group walks in a word metric |
| [Necessary exponent bounds](#necessity-for-a-general-symmetric-law) | [NecessaryRegion](RandomWalks/NecessaryRegion.lean) | Symmetric finite laws on groups, positive entropy exponent |
| [Simple walks realizing triples](#products-and-the-common-degree) | [SimpleProduct](RandomWalks/SimpleProduct.lean), [ExponentRegion](RandomWalks/ExponentRegion.lean) | Two rational input laws, with the common-degree region conditional on two families |

## Return probabilities and recurrence

Use $p_n=P^n(o,o)$ and $f_n=\Pr_o(T_o^+=n)$, where $T_o^+$ is the first positive return time. The code constructs these coefficients by transition and avoidance recursions. In `Counting.Kernel` the entries are symmetric and nonnegative, the rows are summable with a common upper bound, and the operator acts on counting $\ell^2$. Stochasticity is imposed separately. A `Counting.RegularGraph` has finite neighbor sets of a common positive size and symmetric adjacency. A listed loop counts once.

### Exact returns on the integers

In this subsection the declaration names omit `RandomWalks.IntegerWalk.`. The object `K : Counting.Kernel ℤ` is a nonnegative symmetric array with summable rows of uniformly bounded mass. The predicate `IsWalk K` requires each row to have sum one and $K(x,y)=K(0,y-x)$. The powers start at the identity and satisfy

$$
    K^{n+1}(x,y)=\sum_{z\in\mathbb Z} K(x,z)K^n(z,y).
$$

The sequence `K.first 0` uses the same array with paths killed on returning to zero. Its term at time zero vanishes. The arguments use first-return masses and the renewal identity from [FirstWalk](RandomWalks/FirstWalk.lean).

For a continuous, nonincreasing convex $Q:[0,1]\to[0,1]$ with $Q(0)=1$, [CircleLaw](RandomWalks/CircleLaw.lean) gives the formula in [powers, Lemma 2.1](../source/powers/quantile.tex#L12 "lem:circle"). The angles in `circle_law` run from $-\pi$ to $\pi$. Internally the circle has period one and normalized Haar measure. The symbol at $t$ is $Q(2\lVert t\rVert)$, where the norm is the distance to the nearest integer. [ConvexCosine](RandomWalks/ConvexCosine.lean) pairs the outer quarters of each cosine period with the inner quarters. Convexity compares two pairs of points with the same midpoint. [CosineMass](RandomWalks/CosineMass.lean) integrates against a squared sum of characters to bound finite sums of coefficients. Absolute convergence and Fourier inversion give mass one. [CosineWalk](RandomWalks/CosineWalk.lean) and [ConvexSpectrum](RandomWalks/ConvexSpectrum.lean) identify the entries of every power with the corresponding Fourier coefficients.

In [PowerReturns](RandomWalks/PowerReturns.lean), `hausdorff_iff` proves the equivalence in [powers, Theorem 1.3](../source/powers/results.tex#L55 "thm:moments"). For a measurable $U$ with values in $[0,1]$ almost surely on a probability space, a walk with $p_n=\frac{\mathbb E[U^n]}{n+1}$ at every $n\ge0$ exists exactly when $\Pr(U>t)>0$ for every $0\le t<1$. [WalkFourier](RandomWalks/WalkFourier.lean) proves necessity. Suppose $U\le t<1$ almost surely and choose $t<r<1$. The symbol equals one at zero, so the open set on which it exceeds $r$ has positive Haar mass $c$. Thus $c r^{2n}\le p_{2n}\le\frac{r^{2n}}{2n+1}$. Dividing by $r^{2n}$ and letting $n$ tend to infinity gives a contradiction.

For sufficiency, [UniformTail](RandomWalks/UniformTail.lean) averages the survival functions of uniform distributions on $[0,U]$, using a point mass at zero when $U=0$. [ConvexQuantile](RandomWalks/ConvexQuantile.lean) takes the least point of each closed sublevel set. This yields a continuous convex nonincreasing quantile. The interval on which it vanishes has length $\Pr(U=0)$. [QuantileIntegral](RandomWalks/QuantileIntegral.lean) and [UniformMoments](RandomWalks/UniformMoments.lean) compute the moments by changing the order of integration. [StrictQuantile](RandomWalks/StrictQuantile.lean) and [HausdorffWalk](RandomWalks/HausdorffWalk.lean) prove positivity of the unit step, and full support if $\Pr(t<U<1)>0$ for each $0\le t<1$.

[GammaTransform](RandomWalks/GammaTransform.lean) computes the Laplace transform of the gamma law from its density. In [PowerReturns](RandomWalks/PowerReturns.lean), `power_returns` proves [powers, Theorem 1.1](../source/powers/results.tex#L14 "thm:power") for every real $d\ge2$. The return probability is $(1+n)^{-\frac{d}{2}}$ for all $n\ge0$, the spectral dimension is $d$ and the sum of the first-return probabilities is one at $d=2$. For $d>2$ it is $1-\frac{1}{\zeta(\frac{d}{2})}$, with the zeta value written as its convergent series. A positive unit step certifies generation. The distribution has full support for $d>2$. The paper also gives a formula using the inverse gamma distribution function. The Lean proof uses the moment construction.

[GammaMixture](RandomWalks/GammaMixture.lean) constructs the gamma mixture by integrating the second gamma law against the first. It verifies measurability in the shape parameter. In [LogarithmicReturns](RandomWalks/LogarithmicReturns.lean), `logarithmic_returns` proves [powers, Proposition 3.1](../source/powers/critical.tex#L26 "prop:critical") for every $a>0$, including the exact probabilities, full support, dimension two and recurrence precisely for $a\le1$.

[MomentAtom](RandomWalks/MomentAtom.lean) adds a point mass to the law of $U$ before constructing the steps. [GreenInterpolation](RandomWalks/GreenInterpolation.lean) obtains the target Green sum and preserves dimension by bounding the ratio of the new and old probabilities between two positive constants. In [IntegerRange](RandomWalks/IntegerRange.lean), `return_range` proves [powers, Theorem 1.2](../source/powers/results.tex#L32 "thm:range") in both directions. The attainable first-return masses for full-support walks are $(0,1]$ when $d=2$ and $(0,1)$ when $d>2$.

### The spectral dimension test

`Renewal p f` means that the two sequences are nonnegative, $f_0=0$ and $p=\delta_0+f*p$. Under $p_n\le1$, `Renewal.first_total`, `return_iff` and `return_value` give

$$
\sum_i f_i\le1,\qquad
\sum_i f_i=1\ \Longleftrightarrow\ \sum_i p_i=\infty,\qquad
\sum_i f_i=1-\frac1{\sum_i p_i}\quad\text{if }\sum_i p_i<\infty .
$$

`Dimension.Spectral p d` requires eventual positivity of the even terms and $-\frac{2\log p_{2n}}{\log n}\to d$. In both `Counting.Kernel` with operator norm at most one and `Counting.RegularGraph` the following statements hold without transitivity.

* `spectral_return` gives $\sum_i f_i=1$ exactly when $d<2$, under the hypothesis $d\ne2$.
* `logarithmic_return` assumes $n p_{2n}\asymp(\log n)^{-b}$ eventually. It proves $d=2$ and $\sum_i f_i=1$ exactly when $b\le1$.
* `return_dyadic` gives the exact test by divergence of $\sum_{j\ge0}2^j p_{2\cdot 2^j}$ without any dimension hypothesis.

[DimensionRenewal](RandomWalks/DimensionRenewal.lean) proves the mass identities. [DimensionDyadic](RandomWalks/DimensionDyadic.lean) and [DimensionSpectral](RandomWalks/DimensionSpectral.lean) handle scalar series. [DimensionKernel](RandomWalks/DimensionKernel.lean) proves the necessary comparisons of even and odd terms using symmetry and contractivity. The convention for spectral dimension agrees with [dimensions, Section 1](../source/dimensions/results.tex#L1 "sec:results") because dividing by a fixed root mass does not change the logarithmic limit. A connection to volume growth would require further estimates.

### Two paths between successive hubs

For [rings, Theorem 9.1](../source/rings/dimension.tex#L5 "thm:family") and [rings, Corollary 9.2](../source/rings/dimension.tex#L105 "cor:prob"), `Hitting.Rings.recurrent` and `transient_value` establish the recurrence threshold and the exact probability. In the paper's indexing, for $d>2$ and real $b$,

$$
K_j=2^{(d-2)j},\qquad
l_j=j^{-b}+\frac{3K_j+2j^b}{K_j(2K_j+j^b)},\qquad
q=1-\frac1{2K_1\sum_{j\ge1}l_j}
$$

in the transient case $b>1$. For $b\le1$ the probability is one. Lean indexes the first cell by zero, so `K d j` denotes the paper's $K_{j+1}$.

[Hitting](RandomWalks/Hitting.lean) passes from hitting by a finite time to the eventual probability. [HittingSeries](RandomWalks/HittingSeries.lean) uses a function harmonic away from the root, with finite sublevel sets at the successive cutoffs. [DoublePath](RandomWalks/DoublePath.lean) builds the function by adding half the edge resistance along each of two paths of equal resistance. [RingGraph](RandomWalks/RingGraph.lean) specifies the individual conductances and proves the formula and `finite_time_limit`. This argument computes $q$ directly. Deriving the volume and heat estimates for this graph, or the expansion at $b=1$, requires additional work beyond the series computation.

### The minimum on regular graphs

For the case of a prescribed ball consisting only of the root in [tuning, Theorem 1.1](../source/tuning/statement.tex#L28 "thm:classification"), `Counting.RegularGraph.tree_minimum` and `tree_equality` give $q\ge\frac{1}{D-1}$ for a connected $D$-regular graph with $D\ge3$ and no loop at the root. Equality holds precisely when every vertex away from the root has one neighbor in the preceding distance level and all others in the next level. [GraphHitting](RandomWalks/GraphHitting.lean) identifies the two definitions of $q$ and constructs the distance levels. [GraphMinimum](RandomWalks/GraphMinimum.lean) compares hitting probabilities with $(D-1)^{-\operatorname{dist}(x,o)}$.

[CoverReturn](RandomWalks/CoverReturn.lean) proves the comparison used in [tuning, Section 4](../source/tuning/prefix.tex#L1 "sec:prefix"). Given a covering $\pi:H\to G$, `Cover.lower` gives $q(H,o)\le q(G,\pi o)$. If $H$ is transient and all its vertices are reachable from $o$, `Cover.equality_iff` characterizes equality by injectivity. The construction for a general prescribed ball, the range of attainable values and the quantitative cycle corrections in [defect, Theorem 1.1](../source/defect/cycles.tex#L12 "thm:firstcycle") lie beyond these comparisons.

## Renewal bridges

The specialization of [first, Theorem 1.1](../source/first/results.tex#L36 "thm:criterion") to one length ($b=1$) relates assertions (i) and (ii). Assume `Renewal p f`, that $p$ is positive and nonincreasing, and that $f$ is eventually nonincreasing. For $G_n=\sum_{i=0}^n p_i$, `Renewal.local_criterion` proves

$$
G_n^2\frac{f_n}{p_n}\longrightarrow1
\quad\Longleftrightarrow\quad
\frac{(p*p)_n}{2G_np_n}\longrightarrow1 .
$$

The convolution counts a marked visit, including the endpoints. The proof works for bounded and unbounded $G$. Each limit implies the estimate $\frac{G_{\lfloor \frac{n}{8}\rfloor}}{G_n}\to1$ used in the proof, called `Slow p`.

[Convolution](RandomWalks/Convolution.lean) and [Renewal](RandomWalks/Renewal.lean) give the algebra of renewal and survival sequences. [Excursion](RandomWalks/Excursion.lean) and [Bridge](RandomWalks/Bridge.lean) bound the convolution by separating visits near the ends. [Windows](RandomWalks/Windows.lean) and [LocalLimits](RandomWalks/LocalLimits.lean) prove the implications given `Slow p`. [SlowVariation](RandomWalks/SlowVariation.lean) and [LocalCriterion](RandomWalks/LocalCriterion.lean) derive that estimate from the limits themselves. The paper allows averaging over lengths and weaker eventual shape assumptions. Its distributional and transform statements require more than the first moment checked here.

## Point probabilities on finite bridges

[Chebyshev](RandomWalks/Chebyshev.lean) defines `Carne.tail j r`, written $h_j(r)$, by iterating the reflected simple walk on the nonnegative integers from zero. [Moment](RandomWalks/Moment.lean) proves the finite signed sum estimate behind [pointwise, Theorem 2.1](../source/pointwise/moments.tex#L3 "thm:moment"). If $\sum_i|c_i|\le1$ and $\sum_i c_i x_i^m=0$ for $0\le m<r$, then for $0<j<n$,

$$
\left|\sum_i c_i x_i^j\right|^n
\le h_j(r)^{n-j}\left(\sum_i|c_i||x_i|^n\right)^j .
$$

[SpectralBridge](RandomWalks/SpectralBridge.lean) pairs the moments and [FiniteMatrix](RandomWalks/FiniteMatrix.lean) uses the real matrix spectral theorem. In `Carne.finite_reversible_bridge` let $P$ be a finite real matrix satisfying detailed balance with positive weights. Assume $n=k+l$ is even, $k,l>0$, $P^n(o,o)>0$ and every path from $o$ to $x$ using nonzero entries has length at least $r$. Then

$$
\left|\frac{P^k(o,x)P^l(x,o)}{P^n(o,o)}\right|^n
\le h_k(r)^l h_l(r)^k
\left(\frac{\sqrt{P^n(x,x)}}{\sqrt{P^n(o,o)}}\right)^n .
$$

For a stochastic matrix with equal diagonal terms at time $n$ this gives [pointwise, equation (1.3)](../source/pointwise/statement.tex#L32 "eq:line"). The general spectral integral, the sharper polynomial choices, the Gaussian constants, the equality cases and the odd lengths in the paper are outside this finite estimate.

## Transitive walks

In this section $P$ is symmetric and stochastic, and for each $x$ there is a permutation preserving the entries of $P$ and sending $o$ to $x$. Write $`\rho=\|P\|`$ on counting $\ell^2$. Statements about $\frac{f_n}{p_n}$ take limits along $n\to\infty$ with $p_n>0$, expressed by the filter `atTop ⊓ principal {n | 0 < p n}`. This retains periodic walks. The declarations for kernels and regular graphs belong to `Counting.Kernel` and `Counting.RegularGraph` respectively.

### Diagonal powers

The operator estimate [power, Theorem 1.2](../source/power/statement.tex#L24 "thm:power") uses a separate array $Q$. In `Counting.Kernel.decay` it is symmetric, entrywise nonnegative, positive semidefinite on finite sets, and of norm one. The diagonal $a_i=Q^i(x,x)$ is independent of $x$. In addition to the common upper bound on row sums, assume that for some $s,b>0$ every row has mass at least $e^{2b}$ on entries of size at least $s$. The theorem proves summability and gives a constant $D\ge0$ such that for $n\ge1$

$$
\sum_{i\ge n}a_i\le D/\sqrt n,\qquad a_n\le4D/(n\sqrt n).
$$

The Lean conclusion quantifies $D$ for the given kernel. The paper also states uniform dependence only on $s,b$ and the row bound. Applying the estimate to $\frac{P^2}{\rho^2}$ gives `return_bound` for kernels and regular graphs when $\rho<1$, the corresponding case of [power, Theorem 1.1](../source/power/statement.tex#L9 "thm:main"). It gives $p_n\le C\rho^n n^{-\frac{3}{2}}$ with no support restriction.

1. [Maxima](RandomWalks/Maxima.lean), [FiniteDoob](RandomWalks/FiniteDoob.lean), [FinitePaths](RandomWalks/FinitePaths.lean) and [ChainMaximum](RandomWalks/ChainMaximum.lean) prove the reversible maximum estimates by working with finite path sums and the forward and reversed martingales.
2. [Compression](RandomWalks/Compression.lean), [CompressionDrop](RandomWalks/CompressionDrop.lean) and [VisitBarrier](RandomWalks/VisitBarrier.lean) use the positive eigenvector of a finite restriction to build a stationary chain and control visits after a downward step. [ReturnTail](RandomWalks/ReturnTail.lean) and [PowerDecay](RandomWalks/PowerDecay.lean) convert this control into a tail bound.
3. [PowerRestriction](RandomWalks/PowerRestriction.lean), [FiniteTop](RandomWalks/FiniteTop.lean) and [PowerKernel](RandomWalks/PowerKernel.lean) construct finite restrictions whose top eigenvalues approach one. [HilbertPowers](RandomWalks/HilbertPowers.lean) and [HilbertKernel](RandomWalks/HilbertKernel.lean) pass between matrix entries and operator powers.
4. [TransitiveKernel](RandomWalks/TransitiveKernel.lean) and [SpectralReturn](RandomWalks/SpectralReturn.lean) supply the transitive specialization. [CountingL2](RandomWalks/CountingL2.lean), [CountingKernel](RandomWalks/CountingKernel.lean) and [RegularGraph](RandomWalks/RegularGraph.lean) realize the space and the walk recursions from the original entries or neighbor sets.

### The first-return limit

For [transitive, Theorem 1.1](../source/transitive/results.tex#L27 "thm:criterion"), assume transience, expressed by $\sum_n p_n<\infty$. The theorem `first_limsup` proves

$$
G=\sum_{n\ge0}p_n\rho^{-n}<\infty,\qquad
\limsup_{n\to\infty,\ p_n>0}\frac{f_n}{p_n}=G^{-2}.
$$

Set $a_i=\frac{p_{2i}}{\rho^{2i}}$. The theorems `limit_iff_middle` and `limit_iff_tilt` characterize convergence of $\frac{f_n}{p_n}$ to $G^{-2}$ by either of the following conditions.

$$
\lim_{m\to\infty}\limsup_{n\to\infty,\ p_n>0}
\sum_{m<i<n-m}\frac{p_i p_{n-i}}{p_n}=0,\qquad
\lim_{j\to\infty}\sum_{i=0}^{j+1}a_i
\left(\frac{a_j}{a_{j+1}}\right)^i=\sum_{i\ge0}a_i.
$$

`middleVisits` takes a strict cut, so $m$ here corresponds to $m+1$ in [transitive, equation (1.2)](../source/transitive/results.tex#L15 "eq:middle"). In [transitive, equation (1.3)](../source/transitive/results.tex#L37 "eq:tilt") the upper index is $n=j+1$. The quantity $b_i$ of that paper is `midpoint p i`, namely $\frac{p_{2i}^2}{p_{4i}}$. The Lean function `Tilt.b a j i` instead means $a_i e^{i d_j}$ with $d_j=\log(\frac{a_j}{a_{j+1}})$. We write $c_j=a_j e^{j d_j}$ for `Tilt.c a j`.

* [Critical](RandomWalks/Critical.lean) and [CriticalMass](RandomWalks/CriticalMass.lean) treat exponential reweighting and the critical first-return mass. [TiltRecord](RandomWalks/TiltRecord.lean), [TiltKernel](RandomWalks/TiltKernel.lean) and [TiltColumn](RandomWalks/TiltColumn.lean) relate log-convex moments and normalized columns to the tilt.
* [KilledRenewal](RandomWalks/KilledRenewal.lean) derives the renewal equation from the operator killed at $o$. [FirstShift](RandomWalks/FirstShift.lean), [OddGap](RandomWalks/OddGap.lean), [FirstLimit](RandomWalks/FirstLimit.lean) and [FirstWalk](RandomWalks/FirstWalk.lean) give the fixed-shift comparisons and the limsup result for the original walk.
* [MiddleCriterion](RandomWalks/MiddleCriterion.lean) and [BothShifts](RandomWalks/BothShifts.lean) compare the two ends of the renewal convolution to its middle. [Midpoint](RandomWalks/Midpoint.lean), [FullCriterion](RandomWalks/FullCriterion.lean) and [FullWalk](RandomWalks/FullWalk.lean) prove in particular `limit_of_midpoint`. Summability of $\frac{p_{2i}^2}{p_{4i}}$ suffices for critical summability, small middle and the full ratio limit, without assuming transience separately.
* [FullPower](RandomWalks/FullPower.lean) gives sufficient tests including `limit_of_tilt_records`. For a summable sequence $g$ positive at positive times it suffices to bound $\frac{c_i}{g_i}$ at its running maxima over positive indices. [TiltLimit](RandomWalks/TiltLimit.lean), [TiltBridge](RandomWalks/TiltBridge.lean) and [TiltWalk](RandomWalks/TiltWalk.lean) prove the equivalence with the finite tilted sums.

These are coefficient and bridge expectation statements. The path range and the joint law of return lists require additional probabilistic arguments in the papers.

### Norm below one

For $\rho<1$, `subunit_limit` proves critical summability and the full ratio limit in [barrier, Corollary 1.2](../source/barrier/results.tex#L29 "cor:middle") without any finiteness assumption on the rows. There are two ways to reach this conclusion.

* The qualitative proof treats finite intervals of tilted powers. [TiltStopping](RandomWalks/TiltStopping.lean), [IntervalKernel](RandomWalks/IntervalKernel.lean), [IntervalWindow](RandomWalks/IntervalWindow.lean), [IntervalDrop](RandomWalks/IntervalDrop.lean), [IntervalCost](RandomWalks/IntervalCost.lean), [IntervalLoss](RandomWalks/IntervalLoss.lean) and [IntervalVisits](RandomWalks/IntervalVisits.lean) compare their sums with visits in a finite stationary chain. [IntervalSmall](RandomWalks/IntervalSmall.lean), [IntervalAverage](RandomWalks/IntervalAverage.lean), [IntervalRecord](RandomWalks/IntervalRecord.lean), [IntervalHeavy](RandomWalks/IntervalHeavy.lean) and [IntervalTransfer](RandomWalks/IntervalTransfer.lean) give the estimates at record indices and the passage to all indices. [IntervalWalk](RandomWalks/IntervalWalk.lean) concludes via `subunit_tilt` and the tilt criterion.
* The quantitative proof obtains the summable majorant in part (a) of [barrier, Theorem 1.1](../source/barrier/results.tex#L10 "thm:main"). [RecordMaximum](RandomWalks/RecordMaximum.lean) and [RecordStop](RandomWalks/RecordStop.lean) include a weight at the end of the stopped path. [RecordClip](RandomWalks/RecordClip.lean), [RecordDrop](RandomWalks/RecordDrop.lean) and [RecordLoss](RandomWalks/RecordLoss.lean) adjust a finite restriction and control the resulting loss in the stationary norm. [RecordVisits](RandomWalks/RecordVisits.lean) and [RecordRate](RandomWalks/RecordRate.lean) give a recurrence for the tails. [RecordOrbit](RandomWalks/RecordOrbit.lean) and [RecordPower](RandomWalks/RecordPower.lean) use three averages of iterates of the same column at a record. In `Counting.Interval.tilted_power` the transitive positive semidefinite operator has norm one, nonnegative entries and common row sum greater than one. Its moment profile and convergence of its slopes to zero are explicit hypotheses. [RecordWalk](RandomWalks/RecordWalk.lean) supplies them for $\frac{P^2}{\rho^2}$.

In particular, `subunit_tilt_bound` gives $c_m\le C m^{-\frac{3}{2}}$. The bounds `subunit_midpoint` and `subunit_even_visit` give, for $1\le 2m\le n$,

$$
\frac{p_{2m}^2}{p_{4m}}\le C m^{-3/2},\qquad
\frac{p_{2m}p_{2(n-m)}}{p_{2n}}\le C m^{-3/2}.
$$

The second inequality controls one even visit. The quantitative sum over all middle times in [barrier, equation (1.3)](../source/barrier/results.tex#L33 "eq:middle") also requires the other parities.

### Unit norm

For $\rho=1$ the Lean application to [amenable, Theorem 1.1](../source/amenable/results.tex#L14 "thm:amenable") assumes finite rows and transience. The additional hypothesis `UnitAlternative p` requires one of the following two bounds to hold for every $n\ge1$, with the same choice of bound and constant $C$ for all $n$.

$$
p_{2n}\le C p_{4n}\qquad\text{or}\qquad p_{2n}\le C n^{-90}.
$$

In the first case the midpoint probability is bounded by $Cp_{2n}$. In the second case `unit_tilt_bound` and `unit_midpoint` give a bound of order $n^{-\frac{5}{4}}$, sufficient for summability. Both cases yield the ratio limit by `unit_limit`. The combined theorem `return_limit` assumes transience. It requires finite row support and `UnitAlternative p` only when $\rho=1$.

[UnitQuarter](RandomWalks/UnitQuarter.lean), [UnitRate](RandomWalks/UnitRate.lean), [UnitOrbit](RandomWalks/UnitOrbit.lean) and [UnitPower](RandomWalks/UnitPower.lean) adapt the quantitative argument to a decreasing threshold for the downward step. [UnitKernel](RandomWalks/UnitKernel.lean) and [UnitWalk](RandomWalks/UnitWalk.lean) apply it to transition probabilities. The geometric reduction in [amenable, Lemma 2.1](../source/amenable/growth.tex#L5 "lem:growth") supplies the alternatives in the paper. Lean leaves that input explicit. The stronger exponent $\frac{3}{2}$ at unit norm and the volume gain of [barrier, Theorem 1.3](../source/barrier/results.tex#L65 "thm:kernel") use further estimates.

## Stopping with a cap on the terminal law

Here $P$ is a locally finite stochastic matrix reversible with respect to vertex masses $m(x)\ge1$. We assume `Weighted.Escapes`, meaning that every nonempty finite set has an edge leaving it, and take $v>0$. Holding is allowed, and the degree and mass need no common upper bound. Write $T(v)$ for the stopping cost at terminal density cap $\frac{1}{v}$ relative to $m$ and $h(n)=\frac{P^{2n}(o,o)}{m(o)}$. The full sequence of return densities is `Weighted.density G o` for a graph `G`.

### Optimality and the obstacle

For a point source and locally finite transitions, the iteration in [stopping, Lemma 2.1](../source/stopping/filling.tex#L9 "lem:filling") and [dimensions, Lemma 2.1](../source/dimensions/curve.tex#L5 "lem:cost") takes the form

```math
f(x)=\frac{\mathbf1_{\{o\}}(x)}{m(o)},\qquad
u_0=0,\qquad u_{k+1}=(f+Pu_k-1/v)_+ .
```

`Weighted.Admissible` describes the conservation of mass at each time. If $d_k$ is the cumulative departure density before time $k$, the stopped density through time $k$ is $f+Pd_k-d_{k+1}$. Both cumulative densities must be nonnegative and nondecreasing, with $d_0=0$ and stopped density at most $\frac{1}{v}$. A cost bound holds when it bounds $\sum_{x\in S}m(x)d_k(x)$ for every finite set $S$ and every $k$.

[Weighted](RandomWalks/Weighted.lean) and [WeightedFilling](RandomWalks/WeightedFilling.lean) define the walk and the iteration. [WeightedDeparture](RandomWalks/WeightedDeparture.lean) proves the limit $u(v)$ is finite, has finite support and is maximal at the root. In [WeightedOptimal](RandomWalks/WeightedOptimal.lean), `earliest` gives pointwise minimality at every time, `terminal_mass` gives total terminal mass one, and `optimal` proves that $\sum_x m(x)u(v)(x)$ is the least feasible cost bound. The proof uses deterministic flows. To realize such a flow by randomized decisions, each positive incoming mass is split using the prescribed outgoing fraction. The probability space and randomization in the paper are outside this formalization.

[WeightedOperator](RandomWalks/WeightedOperator.lean) and [WeightedSymmetry](RandomWalks/WeightedSymmetry.lean) multiply densities by $\sqrt{m(x)}$ to represent the reversible operator as a symmetric contraction on counting $\ell^2$. [WeightedObstacle](RandomWalks/WeightedObstacle.lean) verifies the hypotheses of `Dimension.Obstacle`. In particular the terminal density $f-u(v)+Pu(v)$ satisfies the cap when tested against $P^n f$ and $u(w)$, with equality in the latter test at $w=v$. This step permits the abstract estimates below to be used directly on the graph.

### Growth of the cost and spectral dimension

The necessary inequalities in [obstacle, Theorem 4.1](../source/obstacle/range.tex#L5 "thm:range") and [dimensions, Theorem 1.1](../source/dimensions/results.tex#L22 "thm:range") use the limit $\gamma=\lim_{v\to\infty}\frac{\log T(v)}{\log v}$. Let $a,b$ be the lower and upper limits of $-\frac{\log h(n)}{\log n}$. [WeightedDimension](RandomWalks/WeightedDimension.lean) obtains the following statements from the graph hypotheses.

* At $\gamma=0$, `zero_growth` gives every eventual lower bound strictly below four for $-\frac{2\log h(n)}{\log n}$.
* For $0<\gamma<1$, `region` assumes finite endpoints, specified by the eventual and subsequence bounds in `Dimension.HalfDimensions`. It proves

$$
2-\gamma\le a\le1/\gamma,\qquad
a\le b\le\frac{a(1-\gamma)}{\gamma(a-1)}.
$$

* For $1\le\gamma<\infty$, `spectral` gives spectral dimension $\frac{2}{\gamma}$, including the critical case of [dimensions, Proposition 3.1](../source/dimensions/bounds.tex#L25 "prop:critical"). For $\gamma=\infty$, `infinite_growth` gives spectral dimension zero.

In the abstract proof [Obstacle](RandomWalks/Obstacle.lean), [ObstaclePotential](RandomWalks/ObstaclePotential.lean) and [ObstacleWindow](RandomWalks/ObstacleWindow.lean) give the finite comparisons of [obstacle, Proposition 2.1](../source/obstacle/comparison.tex#L29 "prop:finite"). [ObstacleGrowth](RandomWalks/ObstacleGrowth.lean) and [ObstacleSpectral](RandomWalks/ObstacleSpectral.lean) treat the powers at and above the critical exponent. [ObstacleTail](RandomWalks/ObstacleTail.lean) and [ObstacleSubcritical](RandomWalks/ObstacleSubcritical.lean) give summability and initial power bounds below it. [ObstacleDifference](RandomWalks/ObstacleDifference.lean), [ObstacleBlocks](RandomWalks/ObstacleBlocks.lean) and [ObstacleRefined](RandomWalks/ObstacleRefined.lean) test against a difference of two obstacle solutions and reuse the same vector on successive dyadic blocks. [ObstacleRegion](RandomWalks/ObstacleRegion.lean) and [ObstacleEnds](RandomWalks/ObstacleEnds.lean) yield the restrictions on the exponents. The constructions of trees and ladders realizing the admissible pairs are separate results of the papers.

### Sharp logarithmic estimates at linear cost

Under $T(v)\asymp v$ for large $v$, `Weighted.linear_bounds` proves the case $\delta=0$ of [obstacle, Theorem 1.1](../source/obstacle/results.tex#L21 "thm:critical"). There are constants $c,C>0$ such that for every sufficiently large integer $n$,

$$
\frac{c\log\log n}{n\log n}\le h(n)\le\frac{C\log\log n}{n}.
$$

[ObstacleLinear](RandomWalks/ObstacleLinear.lean) gives the upper estimate and a preliminary lower bound of order $\frac{1}{n\log n}$. The extra factor $\log\log n$ in the lower estimate comes from the walk killed on leaving the support of $u(v)$. [WeightedKilled](RandomWalks/WeightedKilled.lean) and [WeightedKilledHeat](RandomWalks/WeightedKilledHeat.lean) bound its heat content by $v^2h(n)$ at time $2n$, as in [obstacle, equation (2.7)](../source/obstacle/comparison.tex#L68 "eq:killed"). [WeightedSurvival](RandomWalks/WeightedSurvival.lean) and [WeightedTwoCaps](RandomWalks/WeightedTwoCaps.lean) compare survival at successive times by log-convexity. In [obstacle, Proposition 2.3](../source/obstacle/comparison.tex#L87 "prop:twocaps"), for $0<w<v$ and $0<q<1$, `Weighted.two_caps` gives either

$$
v h(n)\ge q^n
\quad\text{or}\quad
T(v)-T(w)\le \frac{2v}{w(1-q)}+v^2h(n)u(v)(o).
$$

[WeightedAlternative](RandomWalks/WeightedAlternative.lean) and [WeightedLinear](RandomWalks/WeightedLinear.lean) choose the two volumes and deduce the stated bound. The examples attaining the two orders, the extension to $T(v)\asymp v(1+\log v)^\delta$ for $\delta\ne0$, and the integrated Green identity of [stopping, Theorem 1.1](../source/stopping/identity.tex#L11 "thm:green") require further arguments in the papers.

## Information and the largest atom

[FiniteLaw](RandomWalks/FiniteLaw.lean) defines a law by positive real weights on a finite support, with zero weight elsewhere. [LawProduct](RandomWalks/LawProduct.lean) constructs convolution and the endpoint laws for independent increments. [LawEntropy](RandomWalks/LawEntropy.lean) proves subadditivity of entropy and a variational inequality for the information gained from a fixed factor. [LawImage](RandomWalks/LawImage.lean) includes images of laws, monotonicity of entropy under maps, a cross-entropy bound and the compatibility of homomorphisms with convolution powers.

Let $X_n=\xi_1\cdots\xi_n$ be the product of increments with law $\mu$ on a group $G$. Write $H_n=H(X_n)$ and $a_n=-\log\max_x\Pr(X_n=x)$. For $Y=f(\xi_1)$ let $b$ bound $-\log\Pr(Y=y)$ on the support of $Y$. With $N\ge1$ and $0<\delta\le\min(1,N^{-1}\sum_{i=1}^N I(Y;X_i))$, `Law.Observation.finite` in [ObservationBound](RandomWalks/ObservationBound.lean) proves the finite support case of [peres, Theorem 1.1](../source/peres/results.tex#L19 "thm:information"). It gives

$$
\sum_{j=0}^{J-1}\exp\left(-256\frac{a_{2^j}^2}{2^j\delta}\right)
\le\frac{130\delta+32e^{48}(b^2+2b+\delta)}{\delta^2}
$$

whenever $2^j\le N$ for all $0\le j<J$. Neither the group nor the codomain of $f$ has to be finite.

### Conditional probabilities and the two blocks

The proofs in `Law.Observation` work with finite lists of increments. [ObservationPaths](RandomWalks/ObservationPaths.lean) defines valid lists and computes expectations over their products. [Posterior](RandomWalks/Posterior.lean) and [PosteriorStep](RandomWalks/PosteriorStep.lean) construct the likelihood ratio of the observed value given the endpoint and control its conditional averages. Each term of the score uses the corresponding suffix of the path, since the increments preceding that suffix have been revealed. [PosteriorScore](RandomWalks/PosteriorScore.lean) proves both estimates of [peres, Lemma 2.1](../source/peres/posterior.tex#L19 "lem:ratios"), allowing unequal lengths in `likelihood_blocks`.

[ObservationInfo](RandomWalks/ObservationInfo.lean) defines information by subtracting the conditional entropy from the entropy of the observation. The index in `I μ f i` denotes the number of steps following the first, so this is $I(Y;X_{i+1})$. The expected score divided by the length is the average information. [ObservationMoments](RandomWalks/ObservationMoments.lean) and [ObservationVariance](RandomWalks/ObservationVariance.lean) control the positive part of the normalized score $Z_m$. They give the dyadic conclusion of [peres, Proposition 2.2](../source/peres/posterior.tex#L52 "prop:variance"),

$$
\sum_{j\ge0}\operatorname{Var}((Z_{2^j})_+)\le 2b^2+4b,
$$

and the resulting bound on the small information event $A_m\le\frac{\delta}{4}$, where $A_m=-m^{-1}\log\Pr(X_m=x)$ evaluated at $x=X_m$.

For the full observation $Y=\xi_1$, [InformationVariance](RandomWalks/InformationVariance.lean) and [SmallInformation](RandomWalks/SmallInformation.lean) also give a direct estimate from subadditivity of the information of two blocks. For every finite range of dyadic lengths starting at one, the sum of $\operatorname{Var}(A_m)$ is at most $2b^2$. [InformationGain](RandomWalks/InformationGain.lean) proves that $I(\xi_1;X_{n+1})=H_{n+1}-H_n$ decreases with $n$. Thus $\frac{H_N}{N}$ is the average information in this case. `Law.information` in [FiniteInformation](RandomWalks/FiniteInformation.lean) gives the same exponential sum bound with numerator $130\delta+128e^{48}b^2$.

Both proofs use [peres, equation (3.1)](../source/peres/blocks.tex#L8 "eq:block"). [SmallInformation](RandomWalks/SmallInformation.lean) and [EndpointCost](RandomWalks/EndpointCost.lean) bound the largest atom by splitting the walk into equal blocks. [BlockScale](RandomWalks/BlockScale.lean) and [BlockAssignment](RandomWalks/BlockAssignment.lean) select a dyadic block length for each dyadic endpoint time. `Law.grouping` in [BlockGrouping](RandomWalks/BlockGrouping.lean) performs the summation of [peres, Lemma 3.1](../source/peres/blocks.tex#L14 "lem:group"), with lower cutoff $T>0$.

### Mean convergence and bounded harmonic functions

Under the divergence condition `Law.Divergent` of [peres, equation (1.2)](../source/peres/results.tex#L36 "eq:series"), `Law.rate_zero` proves $\frac{H_n}{n}\to0$. [GainTests](RandomWalks/GainTests.lean) bounds differences of expectations by entropy gains. [PrefixTV](RandomWalks/PrefixTV.lean) constructs the density of the first $k$ increments given $X_{k+n}$, relative to their product law. Its normalization and Bayes identity are `normalizes` and `bayes`. The square of the mean total variation distance is at most $\frac{2k H_{n+1}}{n+1}$. Thus `Law.prefix_limit` gives convergence in mean for each fixed $k$.

For a real $\mu$-harmonic function $f$ with $|f|\le B$, [HarmonicLaw](RandomWalks/HarmonicLaw.lean) proves for $n\ge1$, $x\in\operatorname{supp}\mu$ and $y\in G$ that

$$
\mu(x)(f(yx)-f(y))^2\le 8B^2 H_n/n .
$$

Under the same divergence condition `Law.liouville` gives constancy on each left coset of the subgroup generated by the support. These are the entropy, mean convergence and harmonic conclusions of [peres, Theorem 1.2](../source/peres/results.tex#L34 "thm:tail") for finite support. The passage to almost sure convergence and tail triviality uses a reverse martingale in the paper. The estimates for infinite support and the variance sum over all lengths also lie outside these formal statements.

## Random direct sums and entropy

Let $F$ have $2^d$ elements, with scalar field $R$ of size two. If $V$ and $U_i$ are $R$-subspaces of $F$ and $a_i$ are independent uniform elements of $F^\times$, `Fields.combine` sends $(v,(u_i)_i)$ to $v+\sum_i a_i u_i$. With $K=\dim V+\sum_i\dim U_i$, [FieldSum](RandomWalks/FieldSum.lean) and [FieldProbability](RandomWalks/FieldProbability.lean) prove

$$
\Pr(\text{the map has a nonzero kernel})\le\frac{2^K}{2^d-1}.
$$

For $2K\le d$ this gives $2^{1-\frac{d}{2}}$ as in [fields, Lemma 3.1](../source/fields/law.tex#L43 "lem:sum"). A nonzero relation determines one multiplier when the others are fixed. `Fields.count` replaces this multiplier by an arbitrary spare scalar and records the relation. The encoding is injective, which gives the probability bound by counting.

[FieldRandom](RandomWalks/FieldRandom.lean) and [FieldProducts](RandomWalks/FieldProducts.lean) allow the multipliers to be successive products of independent uniform factors, with optional inversions and fixed nonzero factors. `products_bound` permits the uniform factors to be obtained through a surjective homomorphism of finite groups. `list_bound` treats distinct indices of a random list. These are the conditional estimates used in [fields, Lemma 4.1](../source/fields/rank.tex#L20 "lem:loss") and [offsets, Lemma 5.1](../source/offsets/rank.tex#L13 "lem:choice") once the relevant uniformity hypotheses hold.

### Rank on a finite window

[FieldPieces](RandomWalks/FieldPieces.lean) groups the vectors $v_t$ of a finite window by a label. `Fields.Direct` means that the spans for distinct labels form a direct sum. Restriction to a subset and multiplication by a common nonzero scalar preserve this property.

In [FieldRanks](RandomWalks/FieldRanks.lean) the labels describe nested partitions, starting with singletons and eventually reaching a common block. A position is kept when, in each block containing it, the spans for the children form a direct sum. For nonzero vectors, `Fields.independent` proves linear independence at the kept positions by descending through the partitions. [FieldLoss](RandomWalks/FieldLoss.lean) allows a discrete random environment. If the probability of failure at any fixed position at level $j$ is at most $e_j$ and $\sum_j e_j=C$, `Fields.expected_rank` gives expected rank at least $(1-C)|T|$ on the window $T$. The failures may be dependent.

[FieldSymbols](RandomWalks/FieldSymbols.lean) and [FieldEntropy](RandomWalks/FieldEntropy.lean) count the fibers of a linear map with a fixed translation. For independent uniform symbols $x_t$ in a finite field $R$, the entropy of $b+\sum_{t\in T}x_t v_t$ is the rank times $\log|R|$. [FieldMixture](RandomWalks/FieldMixture.lean) proves an entropy lower bound for discrete mixtures. `Fields.entropy_growth` in [FieldGrowth](RandomWalks/FieldGrowth.lean) combines these facts for a mixture of finite entropy. Assume that a single map $r$ satisfies $r(X(\omega,x))=b(\omega)+\sum_{t\in T}x_t v_t(\omega)$ for every environment $\omega$ and every symbol vector $x$, where $X$ is the endpoint. Under the preceding hypotheses its entropy is at least $(1-C)|T|\log|R|$. This proves the rank argument of [fields, Section 4](../source/fields/rank.tex#L1 "sec:rank") and the estimate in [fields, equation (3.1)](../source/fields/law.tex#L34 "eq:rank") at the level of a given conditional model. The walk construction, the interval loss estimates and the simultaneous Fourier bound on the lists require additional arguments in the paper.

## Shears over a finite field

[Shear](RandomWalks/Shear.lean) defines the linear maps of [shears, equation (3.1)](../source/shears/group.tex#L4 "eq:shear") on $F^2$ and proves the composition law and the involution property in characteristic two. In [ShearChain](RandomWalks/ShearChain.lean) the products act on column vectors. Each gap between pieces contributes a factor $g_i(t)S_t(b_i)h_i$, with $h_i$ fixed. The first piece has the identity as initial matrix. The direction $t$ is shared, and $t,b_1,\ldots,b_q$ are independent uniform field elements.

[ShearPivot](RandomWalks/ShearPivot.lean) uses the last nonzero entry of a relation. If its image under $h_i$ lies on the shear line, it determines $t$. Otherwise the relation and the other parameters determine $b_i$. [ShearCount](RandomWalks/ShearCount.lean) records one bit to distinguish the cases. `Shears.exact_bound` in [ShearProbability](RandomWalks/ShearProbability.lean) bounds failure by $2\cdot \frac{2^K}{2^d}$, where $K$ is the sum of the binary dimensions of the pieces. Thus `Shears.direct_sum` proves [shears, Lemma 6.1](../source/shears/choice.tex#L5 "lem:direct") when $2K\le d$.

### The matrix of parities and a fixed choice

[ShearParity](RandomWalks/ShearParity.lean) and [ShearMarks](RandomWalks/ShearMarks.lean) prove the last probability estimate in [shears, Lemma 5.1](../source/shears/visits.tex#L18 "lem:visits"). For $r$ rows and $k$ columns the probability of dependent rows is at most $\frac{2^r}{2^k}$ when the entries are sums on disjoint nonempty sets of independent fair bits. [ShearRows](RandomWalks/ShearRows.lean) builds a right inverse of a matrix with independent rows and uses it over the extension field. [ShearSamples](RandomWalks/ShearSamples.lean) applies this to [shears, equation (5.1)](../source/shears/visits.tex#L12 "eq:row"). The earlier shears in each gap are then incorporated into $g_i(t)$ by conditioning on their parameters.

[ShearDirect](RandomWalks/ShearDirect.lean) passes from injectivity to directness of the spans of the selected vectors, including a common initial change of coordinates. [ShearTest](RandomWalks/ShearTest.lean) bounds $K$ by the number of selected visits. With at most $\frac{d}{2}$ such visits on each path, [ShearChoice](RandomWalks/ShearChoice.lean) and [ShearSelect](RandomWalks/ShearSelect.lean) prove the averaging step in [shears, Lemma 6.2](../source/shears/choice.tex#L27 "lem:choice"). For a discrete distribution of these tests with row dependence probability at most $\epsilon$, `Shears.choice` gives one direction and one list of coefficients for which the probability of failure of directness is at most $\epsilon+2^{1-\frac{d}{2}}$. The number of rows, the parts and the vectors may vary with the path. The excursion bounds needed to estimate $\epsilon$ and the realization of the tests on the cycles belong to the paper.

## Word distance and the maximum along a path

[WalkDistance](RandomWalks/WalkDistance.lean) uses a natural-valued length with finite unit sphere, the triangle inequality, inversion symmetry and a length-one first letter shortening each nonidentity element. These conditions give a word metric. [WalkMaximum](RandomWalks/WalkMaximum.lean) puts a finite law on lists of independent increments and proves that their ordered product has the walk law. Let $D_n$ be the distance from the identity, $M_n$ the running maximum and $J_n$ the largest step by time $n$.

[BallOverlap](RandomWalks/BallOverlap.lean) proves the finite-law group case of [quantiles, Lemma 2.1](../source/quantiles/levels.tex#L3 "lem:close") and [quantiles, Lemma 2.2](../source/quantiles/levels.tex#L25 "lem:even"). [EndShell](RandomWalks/EndShell.lean) treats the first crossing by induction on the remaining length, using an extra independent step when the remaining length is odd. Summing the possible levels in [CrossingShell](RandomWalks/CrossingShell.lean), `Law.Symmetric.ball_jump` and `Law.Symmetric.ball_largest` prove the word-metric case of [quantiles, Theorem 1.1](../source/quantiles/results.tex#L10 "thm:small"). For symmetric finite-support walks, integers $1\le n\le m$ and $r\ge0$,

```math
  \Pr(D_m\le r)\,\mathbb E M_n
       \le 4r+\mathbb E J_n+\mathbb E D_1
       \le 4r+2\mathbb E J_n.
```

For steps bounded by $B$, [CrossingRestart](RandomWalks/CrossingRestart.lean) gives a geometric tail by restarting at a crossing. [WalkSecond](RandomWalks/WalkSecond.lean) proves $\mathbb E M_n^2\le(2\mathbb E M_n+B)\mathbb E M_n$ by expanding the square after an increase of the running maximum. Both arguments allow nonsymmetric walks. [WalkQuantiles](RandomWalks/WalkQuantiles.lean) proves the existence of an integer median. On an infinite group with symmetric generating law, `Law.Symmetric.ball_eventually_small` proves that the probability of each fixed ball tends to zero. Then `Law.Symmetric.quantiles` proves that for all sufficiently large $n$ and every integer median $r$ of $D_n$,

$$
    \frac r2\le \mathbb E D_n\le\sqrt{\mathbb E D_n^2}
           \le\sqrt{\mathbb E M_n^2}\le18r.
$$

This gives the median, mean and second moment comparison of [quantiles, Theorem 1.2](../source/quantiles/results.tex#L26 "thm:graph") for finite-support group walks. Other quantile levels, general moment orders, unbounded steps, the diffusive lower bound and the extension to transitive graphs are treated in the paper.

## Speed, entropy and return exponents

Write $L_n=\mathbb E D_n$, $H_n=H(X_n)$ and $R_n=-\log\Pr(X_{2n}=e)$. [PowerAt](RandomWalks/PowerAt.lean) defines `PowerAt f a` by upper and lower power bounds with $a>0$. For $a>0$, `PowerAt.exp_iff` proves equivalence to eventual positivity and $\frac{\log f(n)}{\log n}\to a$. [CompareExponents](RandomWalks/CompareExponents.lean) compares exponents using eventual inequalities with constant multiplicative and additive errors. `Law.Exponents` in [WalkExponents](RandomWalks/WalkExponents.lean) uses the three functions of the walk itself, in the order $L,H,R$.

### Necessity for a general symmetric law

The input is a finitely supported symmetric law with real probabilities on a group with a word length. [LawReflection](RandomWalks/LawReflection.lean) proves positivity of the even returns by the collision identity. [LengthEntropy](RandomWalks/LengthEntropy.lean) proves $R_n\le H_n\lesssim1+L_n$ by summing weights over word balls. [DriftGain](RandomWalks/DriftGain.lean) tests the first-step information with the change in length on removing a letter. It bounds $(L_{n+2}-L_n)^2$ by $8B^2(H_{n+1}-H_n)$ for a positive step bound $B$. Summing gives $L_n^2\lesssim1+n H_n$.

Set $a_n=-\log\max_g\Pr(X_n=g)$. [InformationTail](RandomWalks/InformationTail.lean) proves for $k,n\ge1$ that

```math
   A\ge\max\{1,\log k,a_{kn}\}
       \quad\Longrightarrow\quad
   \Pr(-\log\mu^{*n}(X_n)>3A)\le\frac{2A}{k}.
```

[EntropySeries](RandomWalks/EntropySeries.lean) sums the bounds on successive truncations of the information. For $0<a<\frac{1}{2}$, `Law.entropy_power` in [EntropyPower](RandomWalks/EntropyPower.lean) deduces $H_n=O(n^{\frac{a}{1-a}})$ from $a_m\le m^a$ for all sufficiently large $m$. This argument does not use symmetry. For symmetric walks $a_m\le R_m$.

In [NecessaryRegion](RandomWalks/NecessaryRegion.lean), `Law.Exponents.of_limits` takes the three logarithmic limits and eventual positivity of the three functions. Only the entropy exponent $\beta$ is assumed positive. It proves positivity of the other two and yields `Law.Exponents`. Then `Law.Exponents.necessary` proves

$$
    \beta\le1,\qquad \beta\le\alpha\le\frac{1+\beta}{2},
       \qquad \frac{\beta}{1+\beta}\le\gamma\le\beta.
$$

This proves the necessary inequalities of [triples, Theorem 1.1](../source/triples/results.tex#L16 "thm:open"), including the range $0<\beta<\frac{1}{2}$ for necessity alone. No regular variation or rationality assumption is used here.

### Products and the common degree

[LawMixture](RandomWalks/LawMixture.lean) and [LawClock](RandomWalks/LawClock.lean) give the binomial clock for replacing $\mu$ by $\frac{\delta_e+\mu}{2}$ and compare the entropies. For symmetric laws, [LazyReturn](RandomWalks/LazyReturn.lean) compares the logarithmic costs of even returns before and after adding holding. For independent symmetric coordinates, [LawTensor](RandomWalks/LawTensor.lean) proves additivity of all three functions with the sum length. For a joint law on $G\times F$ with $F$ finite, [LawMarginal](RandomWalks/LawMarginal.lean) bounds the extra entropy by $\log|F|$. Its lemma `first_even_bounds` gives the same bound for the extra logarithmic cost of even returns when the joint law and its first marginal are symmetric. The coordinates may be dependent. The added length in the bounded metric is at most one. `Law.Exponents.change_metric` passes between word lengths.

[LawWeights](RandomWalks/LawWeights.lean) represents rationality by integer multiplicities $D\mu(g)$ for a positive integer $D$. [CyclicTags](RandomWalks/CyclicTags.lean) and [LiftWeights](RandomWalks/LiftWeights.lean) assign distinct nonzero cyclic coordinates in opposite pairs. For two symmetric generating laws with denominators $D,E$, `Law.project_product` in [SimpleProduct](RandomWalks/SimpleProduct.lean) identifies the projection of the resulting uniform walk at every time as the independent product of the two walks with holding. `Law.product_exponents` proves the two-factor case of [triples, Lemma 2.1](../source/triples/products.tex#L5 "lem:product"). The degree is $16DE$, the support excludes the identity and generates the whole group, and a three-step return has positive probability. The three exponents are the coordinatewise maxima of the input exponents. [SimpleReturn](RandomWalks/SimpleReturn.lean) supplies positive return probabilities at all times $n\ge3$ and the same limiting return exponent through all large integers.

For sufficiency, [ExponentRegion](RandomWalks/ExponentRegion.lean) assumes two families of symmetric generating walks on groups of exponential growth, each with a denominator independent of the parameters. The family in [triples, Lemma 3.1](../source/triples/factors.tex#L5 "lem:speed") must realize $(\alpha,s,\frac{s}{1+s})$ for every $\frac{1}{2}\le\alpha\le1$, where $`s=\max\{\frac{1}{2},2\alpha-1\}`$. The family in [triples, Lemma 3.2](../source/triples/factors.tex#L67 "lem:equal") must realize $(\beta,\beta,\gamma)$ for every $\frac{1}{2}\le\beta\le1$ and $\frac{\beta}{1+\beta}\le\gamma\le\beta$. Assuming these families, `Law.common_degree` chooses one degree before the triple is specified. `Law.region` in [NecessaryRegion](RandomWalks/NecessaryRegion.lean) then proves that for $\beta\ge\frac{1}{2}$ the inequalities above are equivalent to realization at that degree by a uniform walk as above on a group of exponential growth. The constructions of the two input families and the statements about Hilbert compression remain in the papers.

## Reproducing the checks

Use Lean and mathlib 4.29.1. From this directory run

```sh
lake build
lake env lean Audit.lean
```

[RandomWalks.lean](RandomWalks.lean) collects the imports. [Audit.lean](Audit.lean) follows the dependencies of every declaration in the imported project modules, including private ones. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. The check concerns the Lean statements. The preceding sections state the hypotheses and relate them to the assertions in the papers.

To inspect individual statements, save the following example in this directory as `Example.lean` and run `lake env lean Example.lean`.

```lean
import RandomWalks

#check RandomWalks.IntegerWalk.circle_law
#check RandomWalks.IntegerWalk.convex_spectrum
#check RandomWalks.IntegerWalk.hausdorff_iff
#check RandomWalks.IntegerWalk.hausdorff_walk
#check RandomWalks.IntegerWalk.power_returns
#check RandomWalks.IntegerWalk.logarithmic_returns
#check RandomWalks.IntegerWalk.return_range
#print axioms RandomWalks.IntegerWalk.return_range
#check RandomWalks.Counting.RegularGraph.logarithmic_return
#check RandomWalks.Counting.Kernel.subunit_limit
#check RandomWalks.Weighted.linear_bounds
#print axioms RandomWalks.Weighted.linear_bounds
#check RandomWalks.Law.Observation.finite
#check RandomWalks.Fields.entropy_growth
#check RandomWalks.Shears.choice
#check RandomWalks.Law.Symmetric.quantiles
#check RandomWalks.Law.Exponents.of_limits
#check RandomWalks.Law.Exponents.necessary
#check RandomWalks.Law.product_exponents
#check RandomWalks.Law.region
```
