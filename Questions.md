# Questions in the literature

[Reading guide](pdf/guide.pdf) · [Articles by subject](Contents.md) · [Lean proofs](lean/Proofs.md)

Each entry gives the formulation in the linked version and the extent of the answer in this collection. Page numbers for external works refer to the versions cited. The short titles below open the relevant page of an article. The TeX links lead to the statements.

1. [First returns and the range](#first-returns-and-the-range)
2. [Distances and local times](#distances-and-local-times)
3. [Geometry and energy](#geometry-and-energy)
4. [Renewal and approximation](#renewal-and-approximation)
5. [Joint exponents and compression](#joint-exponents-and-compression)
6. [Escape and cautiousness](#escape-and-cautiousness)
7. [Large atoms and bounded harmonic functions](#large-atoms-and-bounded-harmonic-functions)
8. [Polynomial relations and group structure](#polynomial-relations-and-group-structure)
9. [Three problems about Rényi entropy](#three-problems-about-rényi-entropy)

## First returns and the range

For a walk started at $o$, write $p_n$ for the return probability at time $n$, $f_n$ for the first positive return probability at $n$ and $\rho$ for the spectral radius. A bridge has law conditional on $X_n=o$. Lengths in all bridge limits satisfy $p_n>0$. Put

$$
\ell=\left(\sum_{j\ge0}p_j\rho^{-j}\right)^{-1}
     =1-\sum_{j\ge1}f_j\rho^{-j}.
$$

The ordinary escape probability uses the unweighted Green sum. The two constants agree at $\rho=1$.

### Tang, Conjectures 1.1, 1.4 and 6.11

For transient simple random walk on a connected locally finite vertex-transitive graph, all three assertions hold.

- [Conjecture 1.1, p. 1](https://arxiv.org/pdf/2106.03174v2#page=1), recorded there as folklore, gives $p_n\le C\rho^n n^{-\frac{3}{2}}$ with $C$ depending on the walk. See [Returns at the spectral radius, Theorem 1.1](pdf/power.pdf#page=1) ([TeX](source/power/statement.tex#L9)).
- [Conjecture 1.4, pp. 2–3](https://arxiv.org/pdf/2106.03174v2#page=2) gives $f_n\asymp p_n$ and $\frac{f_n}{p_n}\to\ell^2>0$. See [First returns on transitive graphs, Theorem 1.1](pdf/harmonic.pdf#page=1) ([TeX](source/harmonic/results.tex#L17)).
- For [Conjecture 6.11, p. 23](https://arxiv.org/pdf/2106.03174v2#page=23), record the positive return times to $o$ up to $\lfloor\frac{n}{2}\rfloor$ from each end. The lists converge jointly in total variation to independent lists. Each has $j$ entries with probability $\ell(1-\ell)^j$. Its entries are partial sums of independent gaps of law $\frac{f_i\rho^{-i}}{1-\ell}$, independent of the number of entries. Tang explains the implication from Conjecture 1.4. The same first-return theorem gives the two lists together.

For [condition (6.1) and the discussion following Example 6.6, pp. 18–20](https://arxiv.org/pdf/2106.03174v2#page=20), for $1\le m\le\frac{n}{2}$ the expected number of visits to $o$ in $[m,n-m]$ on a bridge is at most $C m^{-\frac{1}{2}}$. On $H\wr\mathbb Z$ for a finite nontrivial group $H$ the bound improves to $C\exp(-cm^{\frac{1}{3}})$ for every symmetric finitely supported generating walk. See [Midpoint returns, Corollary 1.2](pdf/barrier.pdf#page=2) ([TeX](source/barrier/results.tex#L29)) and [Iterated wreath products, Corollary 8.1](pdf/lamps.pdf#page=14) ([TeX](source/lamps/applications.tex#L10)).

### Benjamini, Izkovsky and Kesten, Open Problems 1–3

Let $R_n$ count distinct vertices among $X_0,\ldots,X_{n-1}$. The authors use the reciprocal convention for the spectral radius.

For [Open Problem 1, p. 7](https://arxiv.org/pdf/math/0605050v1#page=7), a symmetric finitely supported generating walk on a group satisfies convergence of $\frac{R_n}{n}$ in bridge probability to the ordinary escape probability exactly when the group is amenable. See [Range at spectral radius one, Corollary 1.2](pdf/amenable.pdf#page=2) ([TeX](source/amenable/results.tex#L28)).

Under (1.5)–(1.6) of their paper and for simple walk on a vertex-transitive graph, the answers to [Open Problems 2 and 3, p. 8](https://arxiv.org/pdf/math/0605050v1#page=8) are respectively negative and affirmative. The limiting constant is at most the ordinary escape probability and is positive for transient walks. More precisely, $\frac{R_n}{n}\to\ell$ in bridge probability, including the recurrent case $\ell=0$. See [Possible range limits, Corollary 4.2](pdf/transitive.pdf#page=8) ([TeX](source/transitive/bridge.tex#L82)) for the restriction on any constant limit and [First returns on transitive graphs, Theorem 1.1](pdf/harmonic.pdf#page=1) ([TeX](source/harmonic/results.tex#L17)) for convergence in the transient case.

## Distances and local times

### Benjamini, Izkovsky and Kesten, Open Problem 4

The two assertions about distances in [Open Problem 4, p. 8](https://arxiv.org/pdf/math/0605050v1#page=8) fail for different reasons.

**At a fixed time.** For every $\epsilon>0$ a bipartite Cayley graph of $\mathbb Z$ gives probability greater than $1-\epsilon$ of being within distance two of $o$ at time four, and probability less than $\epsilon$ for the same event on an eight-step bridge. The generating set may depend on $\epsilon$. See [Comparison at a fixed time, Theorem 1.1](pdf/distance.pdf#page=1) ([TeX](source/distance/comparison.tex#L15)). For a fixed graph and fixed integer radius $r\ge1$, the minimum of the ball probabilities over observation times is $\exp(-o(n))$ by [Small balls, Proposition 7.2](pdf/distance.pdf#page=11) ([TeX](source/distance/scope.tex#L49)). The proposed lower bound in the paragraph following Problem 4 is printed with an upper inequality, which already fails at $k=r=1$. Reversing it would force the midpoint probability on the line to tend to one, whereas it tends to zero.

**The maximum over time.** On a fixed Cayley graph of $(\mathbb Z/2\mathbb Z)\wr\mathbb Z^3$, the maximum distance has order $n^{\frac{3}{5}}$ with probability tending to one through even lengths. This exceeds $\sqrt n(\log n)^a$ for every fixed $a$. See [Lamplighter bridges, Theorem 1.1](pdf/height.pdf#page=1) ([TeX](source/height/results.tex#L22)). The authors' separate observation on [p. 10](https://arxiv.org/pdf/math/0605050v1#page=10) about binary lamps on the line holds for their departure-only update rule. The mean maximum has order $n^{\frac{1}{3}}$ by the coupling in [Lamplighter bridges, Section 8](pdf/height.pdf#page=12) ([TeX](source/height/scope.tex#L1)).

Every power $n^\gamma$ with $\frac{1}{3}\le\gamma<1$ occurs on a fixed Cayley graph. For each fixed connected locally finite vertex-transitive graph the maximum is $o(n)$ in probability and mean, with no single sublinear rate valid for all such graphs. See [Prescribed powers, Theorem 1.1](pdf/speeds.pdf#page=1) ([TeX](source/speeds/results.tex#L13)) and [Sublinear escape, Theorem 1.2](pdf/speeds.pdf#page=2) ([TeX](source/speeds/results.tex#L37)).

**One vertex.** The Varopoulos–Carne discussion on [p. 8](https://arxiv.org/pdf/math/0605050v1#page=8) leads to a different estimate. For simple walk on an infinite connected locally finite vertex-transitive simple graph and even $n$, the bridge probability of $X_k=v$ is at most $3^{-\frac{d(o,v)^2}{n}}$ for $0<k<n$. This base is sharp. For each fixed graph and $0<c<\frac{\pi}{2}$ the bound $\exp(-c\frac{d(o,v)^2}{n})$ holds at all sufficiently large admissible lengths. Odd cycles times the line preclude a uniform positive exponent over all graphs and all odd lengths. See [Point probabilities, Theorem 6.1](pdf/pointwise.pdf#page=5) ([TeX](source/pointwise/three.tex#L3)) and [Long bridges, Corollary 7.2](pdf/pointwise.pdf#page=8) ([TeX](source/pointwise/odd.tex#L30)).

### Li and Zheng, Remark 1.3

The extension suggested in [Remark 1.3, p. 2](https://arxiv.org/pdf/2604.10214v3#page=2) concerns the maximum local time. For unconditioned discrete-time walks the upper and lower deviations extend to irreducible symmetric transient transitive walks with finite row support, and also to those with $\rho<1$ and arbitrary row support. The precise deviations on bridges use additional hypotheses on the returns. See [Extreme local times, Theorem 1.2](pdf/occupation.pdf#page=2) ([TeX](source/occupation/results.tex#L47)) and [Lower deviations, Theorem 1.3](pdf/occupation.pdf#page=2) ([TeX](source/occupation/results.tex#L66)).

## Geometry and energy

### Murugan and Shimizu, Problem 12.1

[Problem 12.1, p. 141](https://arxiv.org/pdf/2308.06232v4#page=141) concerns relaxing the restriction $\zeta<1$ in Theorems 4.2 and 5.9. Write $Q$ for the volume exponent, $\beta$ for the time exponent and $\zeta=Q-\beta$. Theorem 4.2 assumes relative volume growth of exponent $Q$. Theorem 5.9 assumes uniform ball volumes comparable to $R^Q$ and an annular capacity upper bound. The following results concern general graphs.

For $\zeta\ge1$ and $\beta\ge p>1$, a lower bound for the $p$-modulus between balls and the annular capacity upper bound together do not imply the Poincaré inequality. At $p=1$ the ball modulus lower bound alone implies the Poincaré inequality for $\zeta=1$ and fails to imply it for $\zeta>1$. See [Failure of the Poincaré inequality, Theorem 1.1](pdf/switches.pdf#page=2) ([TeX](source/switches/statements.tex#L24)), [The endpoint, Theorem 1.1](pdf/modulus.pdf#page=2) ([TeX](source/modulus/criteria.tex#L50)) and [Ball modulus, Corollary 1.2](pdf/capacity.pdf#page=2) ([TeX](source/capacity/results.tex#L41)).

For $\zeta\ge1$ and $\beta>p>1$ the examples in the first theorem also preclude cutoffs of energy $O(R^\zeta)$ with a common rescaled Hölder bound. At $\beta=p$ distance cutoffs have the required bounds. With the Poincaré inequality the positive result follows from [Regular cutoffs, Theorem 1.1](pdf/regularity.pdf#page=2) ([TeX](source/regularity/statement.tex#L36)).

### Eriksson-Bique, Question 1.5

In [Question 1.5, pp. 5–6](https://arxiv.org/pdf/2602.05477v2#page=5), the printed factor $C_A>1$ yields a positive lower bound independent of the ball separation parameter $A$. For the regular local energies there, with doubling and the stated capacity upper bound, the answer is affirmative by [Uniform lower bound, Theorem 1.4](pdf/local.pdf#page=2) ([TeX](source/local/results.tex#L72)).

Allowing each $A$ its own positive lower bound changes the result. For every relative volume exponent $\alpha>\beta\ge p>1$ a compact example has the total energy bound and fails the Poincaré inequality. Requiring the energy inside a specified larger ball gives another condition, with counterexamples for $\alpha\ge\beta+1$. See [Total energy, Theorem 1.3](pdf/local.pdf#page=2) ([TeX](source/local/results.tex#L68)) and [Local energy, Theorem 1.2](pdf/local.pdf#page=2) ([TeX](source/local/results.tex#L64)).

### Barlow and Murugan, Problem 7.7

For the controlled-weight cable systems listed in Lemma 7.5(b) of [Barlow and Murugan, pp. 815–818](https://doi.org/10.4007/annals.2018.187.3.4), metric doubling and the dumbbell condition can hold while elliptic Harnack fails. The construction uses $Q>3$ and $2\le\sigma<Q-1$. See [Harnack failure, Theorem 1.1](pdf/capacity.pdf#page=1) ([TeX](source/capacity/results.tex#L28)) and [Capacity between balls, Proposition 8.1](pdf/capacity.pdf#page=13) ([TeX](source/capacity/cable.tex#L10)).

This answers the cable version of Problem 7.7 with the local cutoff estimate $Cr^{-2}\mu(B(x,r))$. The printed (B4) omits $r^{-2}$. On an interior interval the energy needed is at least a constant times $\frac{1}{r}$, whereas the printed right side has order $r$. The conflict with (2.8) of the original article is detailed after [The local cutoff estimate, equation (9.1)](pdf/capacity.pdf#page=16) ([TeX](source/capacity/scope.tex#L60)).

## Renewal and approximation

### Caravenna, Sun and Zygouras, the extension on p. 5

The paragraph before [Proposition 1.5, p. 5](https://arxiv.org/pdf/1805.01465v4#page=5) proposes slowly varying weights with $R_\infty=\infty$. The limit below also allows $R_\infty<\infty$. For nonnegative $r_i\sim\frac{\varphi(i)}{i}$ with positive slowly varying $\varphi$, put $R_N=\sum_{i=1}^N r_i$ and $a_N=\frac{R_N}{\varphi(N)}$. Under $a_N(\lambda_N-1)\to\theta$, the analogue of (1.18) holds uniformly on $\delta N\le n\le TN$ for $0<\delta<T<\infty$. See [Dickman renewal limits, Theorem 1.1](pdf/dickman.pdf#page=2) ([TeX](source/dickman/results.tex#L49)). The stronger estimates corresponding to (1.19) and (1.21) have separate necessary and sufficient conditions in [Uniform renewal bounds, Proposition 6.1](pdf/dickman.pdf#page=9) ([TeX](source/dickman/scope.tex#L5)) and [Large deviations, Theorem 5.3](pdf/dickman.pdf#page=8) ([TeX](source/dickman/deviations.tex#L61)). Already $\varphi(i)=(1+\log i)^{-\frac{1}{2}}$ invalidates the direct extension of (1.19) despite $R_\infty=\infty$.

### Zikkos, Question 3.1 and Remark 3.2

Both assertions in [Question 3.1, p. 7, and Remark 3.2, p. 9](https://arxiv.org/pdf/2509.03434v2#page=7) fail under Assumptions 3.1. A power series supported on $\Lambda$ gives a function in every finite $L^p$, $p\ge1$, outside the closed span of those powers. Adding one exponent per gap gives a system $\Gamma$ whose closed span contains the function, although every added coefficient is zero. Thus $\Gamma$ fails hereditary completeness. The examples use unit weight on a compact set of positive measure, or a continuous weight vanishing only at one on the full interval. Theorem 3.5 uses the stronger Assumptions 3.2 and continues to apply under those hypotheses. See [Closed spans of powers, Theorem 1.1](pdf/hereditary.pdf#page=1) ([TeX](source/hereditary/statement.tex#L22)).

## Joint exponents and compression

For a symmetric finitely supported generating law on an infinite finitely generated group, write $L(n)$ for mean word distance, $H(n)$ for Shannon entropy and $R(n)=-\log p_{2n}$ for the cost of returning. Use natural logarithms. Write $(\alpha,\beta,\gamma)$ for the exponents when the three quantities have the forms

$$
L(n)=n^{\alpha+o(1)},\qquad H(n)=n^{\beta+o(1)},\qquad R(n)=n^{\gamma+o(1)}.
$$

### Brieussel and Zheng, Problem 9.3

[Problem 9.3, p. 74](https://arxiv.org/pdf/1510.08040v2#page=74) asks for a nonempty open set of triples. For $\frac{1}{2}\le\beta\le1$ the exact region, including its boundary, is

$$
\beta\le\alpha\le\frac{1+\beta}{2},
\qquad \frac{\beta}{1+\beta}\le\gamma\le\beta.
$$

Its interior gives an affirmative answer. Brieussel and Zheng's Corollary 1.3 already gives the speed and entropy pairs, and [Peres and Zheng, Theorem 1.4](https://arxiv.org/pdf/1609.05174v2#page=3) supplies the lower bound on the return exponent. The joint construction realizes every point on a nonbipartite cubic Cayley graph of exponential growth with any prescribed girth $m\ge3$. See [Joint exponents, Theorem 1.1](pdf/triples.pdf#page=1) ([TeX](source/triples/results.tex#L16)) and [Cubic Cayley graphs, Corollary 11.2](pdf/cubic.pdf#page=14) ([TeX](source/cubic/scope.tex#L30)). The classification is restricted to $\beta\ge\frac{1}{2}$. It leaves Virág's proposed entropy lower bound for groups of exponential growth open.

### Amir, Questions 1, 2 and 6

The tuples in [Question 6, p. 11](https://arxiv.org/pdf/1509.00256v1#page=11) occur on a relatively open four-dimensional family with volume exponent one. In the author's order they are $(\chi,\alpha,\gamma,\beta,1)$, with $\chi$ the Hilbert compression exponent. At $(\alpha,\beta,\gamma)=(\frac{4}{5},\frac{2}{3},\frac{1}{2})$ all $\frac{1}{2}\le\chi\le\frac{4}{7}$ occur. See [Prescribing compression, Theorem 5.1](pdf/triples.pdf#page=5) ([TeX](source/triples/compression.tex#L10)) and [Joint tuples, Corollary 5.2](pdf/triples.pdf#page=6) ([TeX](source/triples/compression.tex#L53)).

[Questions 1 and 2, p. 2](https://arxiv.org/pdf/1509.00256v1#page=2) ask for functions up to constant factors. For rational symmetric finitely supported generating laws, [Transfer to degree three, Theorem 1.1](pdf/cubic.pdf#page=1) ([TeX](source/cubic/results.tex#L11)) preserves the three function orders simultaneously. The exponent region alone does not classify these functions or all possible tuples.

### Brieussel and Zheng, Problem 9.4

[Problem 9.4, p. 74](https://arxiv.org/pdf/1510.08040v2#page=74) seeks the sharp lower bound on equivariant Hilbert compression for simple random walk under $R(n)\le Cn^\gamma$ for some $C>0$. For $\frac{1}{3}\le\gamma<1$ the earlier bounds on the infimum are

```math
\frac{1-\gamma}{1+\gamma}\le\inf\alpha_2^\#\le\frac{1-\gamma}{2\gamma}.
```

The lower bound follows from [Gournay, Theorem 1.1](https://arxiv.org/pdf/1403.1195v5#page=1) after adding holding. The upper example follows from [Brieussel and Zheng, Theorem 1.1](https://arxiv.org/pdf/1510.08040v2#page=3) with $f(x)=x^{\frac{3\gamma-1}{2\gamma}}$, since $`\int_1^w(\frac{s}{f(s)})^2\,ds=\gamma(w^{\frac{1}{\gamma}}-1)`$. See [Comparison with simple walk, Lemma 9.1](pdf/cubic.pdf#page=12) ([TeX](source/cubic/return.tex#L5)) for the change of law.

The extra constraint in [Compression at fixed return cost, Theorem 1.1](pdf/iterations.pdf#page=1) ([TeX](source/iterations/results.tex#L15)) is that both $\alpha$ and $\beta$ equal $\max(\frac{1}{2},\gamma)$. With these exponents fixed a different construction attains compression $\frac{1-\gamma}{2\gamma}$. For $\gamma>\frac{1}{2}$ all compressions between $\frac{1-\gamma}{2\gamma}$ and $1-\gamma$ occur. Restricting to cubic graphs of prescribed girth preserves the infimum by [Compression and change of generators, Section 11](pdf/cubic.pdf#page=14) ([TeX](source/cubic/scope.tex#L1)). The sharp infimum in Problem 9.4 remains undetermined in general.

## Escape and cautiousness

### Hutchcroft and Zheng, comparisons of escape rates

In the setting of [Hutchcroft, p. 4](https://arxiv.org/pdf/2406.17587v1#page=4), the mean distance, every median and the root mean square are comparable at the same sufficiently large time on each fixed infinite connected locally finite transitive graph. The walk is irreducible and symmetric, invariant under a transitive automorphism group, with finite second moment. See [Quantiles of distance, Theorem 1.2](pdf/quantiles.pdf#page=2) ([TeX](source/quantiles/results.tex#L26)).

Changing generators is a separate problem. For speed, entropy and ballisticity, the universal stability assertions for rational symmetric finitely supported generating laws reduce to comparing two cubic walks whose generating sets differ by conjugating a single involution. See [Stability under a change of generators, Corollary 11.1](pdf/cubic.pdf#page=14) ([TeX](source/cubic/scope.tex#L7)) and [Zheng, ICM, Section 2.1, p. 3344](https://doi.org/10.4171/ICM2022/138). This reduction leaves the stability assertion open.

### Erschler and Zheng, Questions 1.2 and 6.1

Both [Question 1.2, p. 3](https://arxiv.org/pdf/2011.07628v2#page=3) and [Question 6.1, p. 23](https://arxiv.org/pdf/2011.07628v2#page=23) have a negative answer. A diffusive simple walk on a group with controlled Følner pairs has distance divided by its mean failing to converge in law. Even the existence of the proposed limit fails before any condition on its density is imposed. See [Normalized distance, Theorem 1.1](pdf/caution.pdf#page=1) ([TeX](source/caution/results.tex#L20)).

For the [equivalence proposed after (1.1)–(1.2), p. 3](https://arxiv.org/pdf/1708.04730v3#page=3), cautiousness implies diffusivity along a subsequence. Already a positive lower probability of staying within one fixed multiple of $\sqrt n$ on that subsequence suffices. The converse with every positive multiple fails in a second example, even when one only tests the endpoint. See [A single radius, Corollary 6.1](pdf/quantiles.pdf#page=10) ([TeX](source/quantiles/scope.tex#L38)) and [Failure of cautiousness, Theorem 1.2](pdf/caution.pdf#page=1) ([TeX](source/caution/results.tex#L30)). Total cautiousness implies diffusivity, one direction of the comparison in [Erschler and Mitrofanov, Question A on p. 9](https://arxiv.org/pdf/2508.20296v1#page=9). The subsequence example does not decide the converse for walks with holding. Without holding, the requirement in Definition 2.6 for every $n\ge1$ already fails at $n=1$ for $0<\epsilon<1$.

## Large atoms and bounded harmonic functions

### The critical bound and a criterion for general upper bounds

A walk is Liouville if every bounded harmonic function is constant. The square-root case discussed by [Gournay, p. 3](https://arxiv.org/pdf/1403.1195v5#page=3) and [Peres and Zheng, p. 2](https://arxiv.org/pdf/1609.05174v2#page=2) already follows from [Guangqian Zhao, Theorem 1 and Corollary 2, p. 2](https://doi.org/10.5281/zenodo.25166324). For any law $\mu$ on a countable group put $`a_n=-\log\|\mu^{*n}\|_\infty`$. Zhao proves that $\liminf_n\frac{a_n}{\sqrt n}<\infty$ implies the Liouville property on the subgroup generated by the support, without symmetry or a finite entropy assumption. [Kotowski and Virág, Theorem 1.1](https://arxiv.org/pdf/1408.6895v2#page=2) had already obtained non-Liouville examples with upper return exponent at most $\frac{1}{2}$.

For nondecreasing $u(n)\ge1$, a symmetric generating non-Liouville walk on some countable group with $R(n)\lesssim u(n)$ exists exactly when, for some $c>0$,

$$
\sum_{j\ge0}\exp\left(-c\frac{u(2^j)^2}{2^j}\right)<\infty .
$$

See [Information and large atoms, Theorem 1.2](pdf/peres.pdf#page=2) ([TeX](source/peres/results.tex#L34)) for necessity. For sufficiency, [One locally finite group, Theorem 1.1](pdf/fields.pdf#page=1) ([TeX](source/fields/results.tex#L20)) gives full support on a fixed metabelian group. Alternatively, [Finite generating sets, Theorem 1.1](pdf/offsets.pdf#page=1) ([TeX](source/offsets/results.tex#L16)) gives a solvable group depending on $u$, of derived length at most three, on which every symmetric finitely supported generating law works.

This is an existence criterion. At the same order $R(n)\asymp\sqrt{n\log\log n}$ there are walks of both types. Compare [Variable lamp sizes, Theorem 6.1](pdf/bubbles.pdf#page=9) ([TeX](source/bubbles/critical.tex#L5)) with $A(t)=\log(et)$ and [Logarithmic corrections, Corollary 1.3](pdf/offsets.pdf#page=2) ([TeX](source/offsets/results.tex#L56)) at $\gamma=\frac{1}{2}$. Restricting the groups to finite iterations of permutational wreath products with a transitive action at each step and finitely generated virtually nilpotent initial and lamp groups gives the different criterion $\sum_n\frac{1}{u(n)^2}<\infty$. See [Iterated wreath products, Theorem 1.1](pdf/envelopes.pdf#page=1) ([TeX](source/envelopes/results.tex#L17)).

### Sharp entropy bounds

For a nondecreasing $u(n)\ge n^{\frac{1}{3}}$, consider symmetric finitely supported generating walks satisfying $R(n)\lesssim u(n)$. The optimal order of the upper bound on $H(N)$ is $\frac{N}{k(N)}$, where $k(N)$ is the least positive integer $k$ such that

```math
\sum_{\substack{n=2^j,\ j\ge0\\ n\le N u(n)}}\exp\left(-k\frac{u(n)^2}{n}\right)\le\frac{1}{2}.
```

One graph for each $u$ realizes this order at all large times. At $u(n)=\sqrt n$ the order is $\frac{N}{\log\log N}$. See [Several observation times, Theorem 1.1](pdf/budget.pdf#page=1) ([TeX](source/budget/results.tex#L23)), [Attaining the bound, Theorem 1.1](pdf/shears.pdf#page=1) ([TeX](source/shears/results.tex#L19)) and [Realization in degree three, Corollary 11.3](pdf/cubic.pdf#page=15) ([TeX](source/cubic/scope.tex#L47)).

The sharp coefficient depends on the time convention. Now let $\mu$ be any law on a countable group, use $a_n$ as above and put $B=-\log\mu(X_1)$. For $0\le\gamma\le\frac{1}{2}$ and $\mathbb E[B(\log\log(e^e+B))^{1-2\gamma}]<\infty$,

$$
\limsup_n\frac{a_n}{\sqrt n(\log\log n)^\gamma}\le K
\quad\Longrightarrow\quad
\limsup_n\frac{H(n)}{n(\log\log n)^{2\gamma-1}}\le\frac{K^2}{4}.
$$

For symmetric walks $R(n)=a_{2n}$. A bound with the same $K$ on $R(n)$ in the premise therefore gives $\frac{K^2}{8}$ on the right, by monotonicity of $a_n$ between even times. The examples attaining the constants have infinite support. See [The entropy coefficient, Theorem 1.2](pdf/constants.pdf#page=2) ([TeX](source/constants/results.tex#L33)) and [Sharpness at every time, Theorem 1.1](pdf/interlaced.pdf#page=1) ([TeX](source/interlaced/results.tex#L15)).

## Polynomial relations and group structure

### Erschler, Frisch and Rychnovsky, Question 1.2

[Question 1.2, p. 3](https://arxiv.org/pdf/2305.13231v1#page=3) has an affirmative answer. Every irreducible integer Laurent polynomial $p$ that is not generalized cyclotomic has the spaced polynomial property at all sufficiently large spacings $N$. For at least two terms, the least logarithmic height of a nonzero Laurent polynomial $u$ with $p\mid u(x^N)$ has order $N^{\dim\operatorname{Newt}(p)}$. Here $\operatorname{Newt}(p)$ is the Newton polytope. See [Spaced polynomials, Corollary 1.2](pdf/spaced.pdf#page=1) ([TeX](source/spaced/results.tex#L26)) and [Heights on a sublattice, Theorem 1.1](pdf/spaced.pdf#page=1) ([TeX](source/spaced/results.tex#L11)).

For such a $p$ in three variables, their Theorem B yields a nonconstant bounded harmonic function for every finite-entropy law generating $G_3(p)$ as a group. See [The harmonic function consequence, Corollary 5.1](pdf/spaced.pdf#page=5) ([TeX](source/spaced/boundary.tex#L18)). The transfer to more general containing blocks in their Theorem C requires separate hypotheses.

### Erschler and Frisch, the Følner conjecture

The [conjecture following Corollary D, p. 5](https://arxiv.org/pdf/2206.11111v3#page=5) includes a necessary growth condition for groups of two-by-two matrices. For a finitely generated linear or virtually nilpotent-by-abelian group, one symmetric generating non-Liouville law of finite second moment implies $\log\operatorname{Fol}(r)\gtrsim r^3$ and $R_\nu(n)\gtrsim n^{\frac{3}{5}}$ for every symmetric generating law $\nu$. See [The cubic lower bound, Theorem 1.1](pdf/linear.pdf#page=1) ([TeX](source/linear/results.tex#L14)). The converse and the distinct Question 1 on the same page remain outside this implication.

### Jacoboni, return estimates for solvable groups

[Jacoboni, Theorems 1 and 2 and Proposition 3, pp. 3–4](https://arxiv.org/pdf/1611.08026v2#page=3) already characterize the metabelian case $R(n)\lesssim n^{\frac{1}{3}}$ and give estimates for torsion derived groups, with a matching bound for split groups of exponential growth. For infinite finitely generated metabelian groups, [Associated primes, Theorem 1.1](pdf/metabelian.pdf#page=2) ([TeX](source/metabelian/results.tex#L43)) computes the orders of the logarithms of the Følner function and inverse spectral profile, and of the return cost, including nonsplit extensions and mixed characteristic. The walk is symmetric and generating with finite second moment. The question on p. 3 for all finitely generated solvable groups is broader.

## Three problems about Rényi entropy

Write $h_q$ for the asymptotic Rényi entropy per step of order $q$. Varying $q$, varying the time at fixed $q$ and forming an empirical distribution give different assertions.

### Golubeva, Pan and Tamuz, differentiability

The [discussion after Theorem 1, p. 2](https://arxiv.org/pdf/2307.15827v4#page=2) concerns differentiability on $(1,\infty)$. Their formula already covers $q>2$ for symmetric finite laws. For every symmetric law on a countable group the derivative at two exists and $h'_2=\log\rho$ by [The derivative at two, Theorem 1.1](pdf/renyirate.pdf#page=1) ([TeX](source/renyirate/results.tex#L12)). Differentiability at general orders between one and two remains open in this class.

### Gournay, Question 6.9 and the follow-up on concavity

For [Question 6.9 and the discussion on pp. 18 and 22](https://arxiv.org/pdf/2610.16834v1#page=18), take the generator of $C_2$ and the two steps $\pm1$ in $C_5$ on the free product $C_2*C_5$. The logarithm of ball size exhibits both signs of the second difference on every arithmetic progression. The same holds for spheres and answers the [MathOverflow question on sphere growth](https://mathoverflow.net/q/187930) about even radii, fixed multiples and a ratio lower bound. The ratios themselves converge. See [Growth on a free product, Theorem 1.1](pdf/support.pdf#page=1) ([TeX](source/support/results.tex#L25)).

For each $0\le p_0<1$ one can violate time concavity at $2,4,6$ simultaneously for $0\le p\le p_0$, including for lazy simple walk on a group of exponential growth. The generating set may depend on $p_0$. See [Concavity at three times, Theorem 1.2](pdf/support.pdf#page=2) ([TeX](source/support/results.tex#L36)) and [One group, Proposition 4.1](pdf/support.pdf#page=5) ([TeX](source/support/scope.tex#L11)). This leaves eventual concavity at a fixed positive order and Question 6.10 about growth classes open.

### Fellin, Klötzer and Sava-Huss, empirical entropy

The proposed equality in [Section 6, pp. 46–47](https://arxiv.org/pdf/2612.37150v1#page=46) fails in the strict gap between the derivatives. For each $0<t_0<1$ a nonsymmetric finitely supported law generating a lamplighter group as a semigroup gives a corner of $\Lambda(t)=t h_{1-t}$ at $t_0$. One can choose an integer $b$ with $`\Lambda'_-(t_0)<\log b<\Lambda'_+(t_0)`$.

For independent samples and a branching walk on a deterministic $b$-ary tree, the almost sure empirical limits agree and lie strictly below the proposed $\Psi_\alpha(\log b)$ simultaneously for $0\le\alpha<1-t_0$. At each fixed such order the gap can be arbitrarily large. See [Empirical entropy on a lamplighter group, Theorem 1.1](pdf/branching.pdf#page=2) ([TeX](source/branching/results.tex#L23)). This example leaves the symmetric case and the theorems under differentiability unaffected.
