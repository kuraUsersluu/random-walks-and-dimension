# Return probabilities and dimension for random walks

[Reading guide](pdf/guide.pdf) · [80 papers by subject](Contents.md) · [Collected PDF, 1,002 pages](Random-Walks.pdf) · [Questions in the literature](Questions.md) · [Lean proofs](lean/Proofs.md) · [MITNC-1.0](#license-and-the-no-claude-exclusion)

At spectral dimension $\frac{5}{2}$, the probability of ever returning to the starting point can be **any number strictly between zero and one**. The [reading guide](pdf/guide.pdf) begins with three examples. One walk takes independent steps on the integers. The other two are simple walks on cubic graphs with identical balls of radius five about their starting vertices. Their return probabilities are

$$
1-\frac{1}{\zeta(\frac{5}{4})}\approx 0.78238,
\qquad \frac{7}{10},
\qquad \frac{3}{4}.
$$

## Origin of the collection

The human maintainer credits **ChatGPT 6.3 Astra** with generating all of this project's mathematical contributions and preparing the manuscripts, proofs, TeX and Lean sources, code and documentation.

The maintainer's role was limited to choosing the research direction, guiding revisions for readability and helping to organize parts of the papers. The maintainer has not read or verified the mathematical content of the papers and claims neither authorship nor credit for the results. **This project makes no claim of priority for any result, idea or method.**

## Citation and corrections

To cite a result, give the article title, theorem or section number and a link to the version you used. **We invite anyone who cites or extends this work to publish their proofs and code.** This is a voluntary request.

- [Report a missing reference](https://github.com/kuraUsersluu/random-walks-and-dimension/issues/new?template=missing-reference.yml) if a result, idea, method or proof has an earlier source that deserves credit. Please identify both passages and give a page, theorem number or link to the earlier work.
- [Report a mathematical or formalization error](https://github.com/kuraUsersluu/random-walks-and-dimension/issues/new?template=proof-correction.yml) with the relevant statement and the step or hypothesis in question.

## Return probabilities at a fixed dimension

Start a walk at $o$. Write $p_n$ for the probability of being at $o$ at time $n$ and $q$ for the probability of visiting $o$ at least once at a positive time. A first step that stays at $o$ counts. When the walk starts afresh at each return, counting visits by time and by order of occurrence gives

$$
\sum_{n\ge0}p_n=\sum_{j\ge0}q^j,
\qquad q=1-\frac{1}{\sum_{n\ge0}p_n},
\qquad \frac{1}{\infty}=0.
$$

The estimate $p_{2n}\asymp n^{-\frac{d}{2}}$ gives $q=1$ exactly when $d\le2$. Knowing just the spectral dimension $d_s=\lim_{n\to\infty}\frac{-2\log p_{2n}}{\log n}$ leaves room for logarithmic factors. At $d_s=2$, even [graphs with identical ball counts](pdf/spheres.pdf) can differ in recurrence.

[Exact return probabilities on the integers, Theorem 1.2](pdf/powers.pdf#page=1) determines the full range of $q$ for symmetric step laws giving positive probability to every integer. At each fixed $d_s>2$ the range is $(0,1)$. At $d_s=2$ it is $(0,1]$.

The [stopping time formula](pdf/stopping.pdf) recovers the sum of return probabilities from an optimization over terminal distributions for reversible chains. The guide also treats a return after departure and, for diffusions, the distinction between hitting a point and entering a neighbourhood.

## Questions from earlier papers

The [detailed index](Questions.md) links each question to its original wording and to the relevant theorem, proof and source file here. The numbering below follows the cited versions.

### Answers and counterexamples

**[Tang, Conjectures 1.1, 1.4 and 6.11](Questions.md#first-returns-and-the-range).** Consider transient simple random walk on a connected, locally finite, vertex-transitive graph. Let $\rho$ be the spectral radius and $f_n$ the probability of a first return at time $n$. The [return estimate](pdf/power.pdf) and [first-return theorem](pdf/harmonic.pdf) give

$$
p_n\le C\rho^n n^{-\frac{3}{2}},
\qquad
\frac{f_n}{p_n}\longrightarrow
\left(\sum_{j\ge0}p_j\rho^{-j}\right)^{-2}>0
\quad\text{along }p_n>0.
$$

A bridge of length $n$ is the walk conditioned to be at $o$ at time $n$. All bridge limits use lengths with $p_n>0$. From each end of the bridge, record the positive return times up to $\lfloor\frac{n}{2}\rfloor$. The two lists converge jointly in total variation to independent copies of the same random list. Tang records the first bound as folklore and explains the implication from Conjecture 1.4 to 6.11.

**[Benjamini, Izkovsky and Kesten, Open Problems 1–4](Questions.md#first-returns-and-the-range).** For a symmetric finitely supported generating walk on a group, the number of distinct vertices visited on a bridge, divided by its length, converges in probability to the ordinary escape probability exactly when the group is amenable. For transient walks in this class and transient simple walks on connected locally finite vertex-transitive graphs, the limit is positive and at most the ordinary escape probability. [Two counterexamples to Problem 4](Questions.md#distances-and-local-times) address distance at a fixed time and maximum distance separately. On one fixed Cayley graph the maximum has order $n^{\frac{3}{5}}$ with probability tending to one along even lengths.

**[Brieussel and Zheng, Problem 9.3](Questions.md#joint-exponents-and-compression).** Consider symmetric finitely supported generating walks on infinite finitely generated groups. The exponents $(\alpha,\beta,\gamma)$ of mean word distance, Shannon entropy and $-\log p_{2n}$ range over a set with nonempty interior. For $\frac{1}{2}\le\beta\le1$ the [exact region](pdf/triples.pdf) is

$$
\beta\le\alpha\le\frac{1+\beta}{2},
\qquad
\frac{\beta}{1+\beta}\le\gamma\le\beta.
$$

Every point, including the boundary, occurs on a [cubic Cayley graph](pdf/cubic.pdf#page=14) of any prescribed girth $m\ge3$.

| Question | Conclusion in the papers |
| --- | --- |
| [Erschler and Zheng, Questions 1.2 and 6.1](Questions.md#escape-and-cautiousness) | For a diffusive walk on a group with controlled Følner pairs, distance divided by its mean can fail to converge in law. |
| [Erschler, Frisch and Rychnovsky, Question 1.2](Questions.md#polynomial-relations-and-group-structure) | Every irreducible integer Laurent polynomial that is not generalized cyclotomic has the spaced polynomial property at all sufficiently large spacings. |
| [Zikkos, Question 3.1 and Remark 3.2](Questions.md#renewal-and-approximation) | Under Assumptions 3.1 a power series can belong to every $L^p$ with $1\le p<\infty$ and lie outside the closed span of its powers. Adding one exponent per gap gives a counterexample to hereditary completeness. |
| [Gournay, Question 6.9](Questions.md#three-problems-about-rényi-entropy) | On a Cayley graph of the free product of cyclic groups of orders two and five, the second differences of logarithmic ball growth take both signs on every arithmetic progression. |

### Variants, extensions and questions that remain open

- **[Geometry and energy](Questions.md#geometry-and-energy).** At modulus exponent one in Murugan and Shimizu's Problem 12.1, the ball modulus bound implies the Poincaré inequality for $p=1$ and can fail to do so for $p>1$. Eriksson-Bique's Question 1.5 has an affirmative answer with the uniform lower bound as printed. Allowing the bound to depend on ball separation admits counterexamples. The counterexample to the cable version of Barlow and Murugan's Problem 7.7 uses the local cutoff estimate with the factor $r^{-2}$.
- **[Local times](Questions.md#distances-and-local-times) and [renewal](Questions.md#renewal-and-approximation).** Li and Zheng's Remark 1.3 concerns deviations of the maximum local time. For irreducible symmetric transient transitive walks without conditioning, the estimates hold with finite row support or with $\rho<1$. For Caravenna, Sun and Zygouras, the slowly varying extension of (1.18) holds. Their stronger estimates (1.19) and (1.21) each require a separate criterion.
- **[Compression and escape](Questions.md#joint-exponents-and-compression).** In Brieussel and Zheng's Problem 9.4, examples attain the known upper bound on the infimum of equivariant Hilbert compression while prescribing the speed and entropy exponents. The sharp general lower bound remains open. The index also gives a family of tuples for Amir's Question 6 and a [reduction of the stability problem](Questions.md#escape-and-cautiousness) for changes of generators.
- **[Bounded harmonic functions](Questions.md#large-atoms-and-bounded-harmonic-functions).** Zhao proved the critical square-root Liouville bound. The papers characterize the nondecreasing upper bounds on $-\log p_{2n}$ compatible with a nonconstant bounded harmonic function for some symmetric generating walk. For [Erschler and Frisch's Følner conjecture](Questions.md#polynomial-relations-and-group-structure), the papers prove the necessary growth bound. They also extend Jacoboni's return estimates to all infinite finitely generated metabelian groups.
- **[Rényi entropy](Questions.md#three-problems-about-rényi-entropy).** For Golubeva, Pan and Tamuz's differentiability question, the derivative of the asymptotic Rényi entropy at order two equals $\log\rho$ for every symmetric law on a countable group. Differentiability between one and two remains open. Nonsymmetric examples disprove the proposed empirical entropy formula of Fellin, Klötzer and Sava-Huss in a gap between one-sided derivatives.

## Proof verification

The manuscripts have been reviewed by AI and have not undergone external peer review. Lean verification covers selected results. The [proof index](lean/Proofs.md) pairs each formal statement and its hypotheses with the corresponding result in the papers.

- **[Integer walks](lean/Proofs.md#exact-returns-on-the-integers).** Lean constructs the transition kernels, derives the first-return probabilities and proves both directions of the range theorem. It also checks the moment criterion and the logarithmic threshold at dimension two.
- **[First returns](lean/Proofs.md#unit-norm).** At spectral radius one, the formal ratio theorem assumes finite row support and one of the two return estimates in `UnitAlternative`. Below one, the formal proof allows arbitrary row support.
- **[Joint exponents](lean/Proofs.md#speed-entropy-and-return-exponents).** Lean proves the necessary inequalities. The realization at a common degree takes two families of walks as inputs. The papers construct these families and give the reduction to degree three with prescribed girth.

Lean 4.29.1 with mathlib 4.29.1 checked all 214 Lean files. The [axiom audit](lean/Audit.lean) traced 3,892 declarations in 213 project modules, including private declarations. The only axioms found were `propext`, `Quot.sound` and `Classical.choice`.

## License and the No Claude exclusion

This collection uses the [MIT + NO CLAUDE License, version 1.0](LICENSE) (`LicenseRef-MITNC-1.0`). It grants permission to use, copy, modify, publish, distribute, sublicense and sell the work subject to the notice and exclusion terms.

**Section 2 grants no rights to Anthropic, PBC or the other parties defined in Section 2(a).** The exclusion covers Anthropic's successors, assigns and affiliates, people acting on behalf of Anthropic or its affiliates, and systems they own, operate or control when those systems run for their benefit. Examples include Claude, Claude Code and automated crawlers. Section 2 reserves rights against those parties for all purposes, including access, scraping, indexing, training, fine-tuning, distillation, evaluation, benchmarking and synthetic data generation. It expressly opts out of text and data mining by those parties.

Keep the copyright notice, permission notice and Section 2 in every copy or substantial portion of the work. Redistributions, sublicenses and derivative works remain subject to Section 2. Licensees may not sublicense, transfer, sell or knowingly provide the work or its derivatives to an excluded party.

Public hosting is permitted. Independent users may choose their own tools, including Claude, for their own non-Anthropic purposes. That choice grants Anthropic no rights to retain or use the material. A citation alone places no licensing obligations on independent work.

The [original MITNC-1.0](https://github.com/the-shop/mitnc/blob/c60939f0d38bcd3368c16680de33d2cf96adb87a/LICENSE) is a source-available license. It covers the rights the holders can grant in these materials. Mathematical facts, ideas and methods as such fall outside copyright.

The [TeX preamble](source/common.tex) adapts an [earlier template](https://github.com/kuraUsersluu/mersenne-primes-and-arithmetic-tensor-geometry/blob/f46234d850b1d9f41bde7c806ebb6f6f0deb7b65/source/common.tex). Third-party materials and dependencies retain their own licenses.

## Reading and rebuilding the papers

The [collected PDF](Random-Walks.pdf) keeps cross-references inside one file. For separate articles, keep the files in `pdf/` together and use a reader that supports links between local PDFs. The [subject index](Contents.md) pairs every PDF with its TeX sources.

To rebuild the guide and the 80 individual papers, use Python 3.10 or later and a TeX distribution with `latexmk`, XeLaTeX, the AMS packages and TikZ. From the repository root run

```sh
python build.py
```

The script writes temporary files under `.build/`, updates the numbered cross-references in `companions.tex` and places the PDFs in `pdf/`. To build a single paper with the supplied references, run `latexmk -xelatex main.tex` in its source directory. Rebuild the full set after changing a title or numbering.

With Lean installed through elan, run the following commands from the repository root to build the formal proofs and repeat the audit.

```sh
cd lean
lake build
lake env lean Audit.lean
```

The [reproduction notes](lean/Proofs.md#reproducing-the-checks) include commands for inspecting individual statements and their axiom dependencies.
