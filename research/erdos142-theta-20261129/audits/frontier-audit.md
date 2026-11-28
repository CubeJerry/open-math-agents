# Erdős 142 theta variant: frontier and nonduplication audit

Research snapshot: 28 November 2026 UTC. This is an ordinary mathematical and source audit, not a new theta formula or an independent replay of the external Lean libraries. The public collaboration database was degraded during this check; cached notes do not establish that there have been no later developments.

## Findings that affect the next research step

1. No meaningful explicit comparison function for the requested `isTheta` theorem was found. The main LTS record says “solved” because of a merged exhaustive subset partition sum; the theta notes explicitly reject that encoding as an answer to the intended asymptotic problem. It must not be treated as a mathematical solution.
2. The current OpenAI manuscript gives an all-length stretched-log upper bound, but the inspected Lean theorem has a different, weaker rate. Neither determines theta, and neither improves the three-term exponent.
3. The newest three-term notes contain an existing claimed removal of the loglog loss from Raghavan's upper bound. Its finite-group Fourier lemma and accounting have external Lean files. The cited analytic interfaces are on paper; this audit found a plausible way to satisfy them and no counterexample to that argument. This is existing public work, not a new bound produced here.
4. No three-term geometric lower construction stronger than the previous signed-profile density
   \[
   \rho_*=(17-6\sqrt2)/28=0.304097093777\ldots
   \]
   was found in the sources checked. Subsequent public notes explicitly credit this construction and prove a restriction on attempts to improve its angular sections.

## 1. The exact distinction in OpenAI/math

The repository snapshot was commit `3344da59991ed94f9ba711217b29c1d760badfa6`. Family 159 is *Quasipolynomial Bounds for Arithmetic Progressions*, dated 23 September 2026. The manuscript's Theorem 1.1 states, for each fixed k ≥ 3,
\[
r_k(N)\le C_kN\exp[-c_k(\log N)^{\varepsilon_k}],
\qquad C_k,c_k,\varepsilon_k>0.
\]
Section 1.2 expressly disclaims an improvement of the three-term exponent.

The source definitions and conclusions must be read together. `OAI.Erdos3.QuantitativeDensityBound k` is defined in `Model.lean` by
\[
\exists C,c,\eta>0\quad\forall N\ge3,\qquad
\operatorname{extremalNumber}(k,N)
\le CN\exp[-c(\log\log N)^{1+\eta}].
\]
`Results/Conclusions.lean` declares `manuscriptQuantitativeDensityTheorem` by projecting `manuscript_main_theorems.1`, and declares the reciprocal-sum theorem by the other projection. The model's maximum uses subsets of `[1,N]` and the expected positive-common-difference AP definition.

The displayed Lean estimate is sufficient for every fixed logarithmic saving: putting x = loglog N gives exp(Bx − c x^(1+η)) → 0. It does not by itself imply the manuscript's stretched-log estimate. The selected comparator and the scope document concern only the reciprocal-sum consequence. The comparator's intentional placeholder is not the implementation proof.

Sources:

- [Family 159 manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/159.md).
- [Model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean).
- [Actual conclusion declarations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean).

The source was read directly. Its transitive imports were not downloaded or kernel-replayed in this round. Reformalizing its elementary logarithmic consequences would duplicate work already identified in the LTS lower-variant notes.

## 2. Three-term upper frontier

Raghavan's [arXiv:2603.27045v3](https://arxiv.org/html/2603.27045v3), Theorem 1.4, gives
\[
r_3(N)\le N\exp\!\left[-\Omega\!\left((\log N/\log\log N)^{1/6}\right)\right].
\]
The abstract states a weaker loglog denominator than the theorem. Proposition 4.2 has rank increment O(L^4), where L = log(2/α), and radius loss charged to the actual log density gain. Lemma 4.5 supplies two sifted sets with logarithmic relative-density loss O(L²) and separate self-energy bounds. These are the precise inputs of the public refinement below.

### Existing public refinement and this audit's assessment

[PedroFilipeCruz, PHASE-II.md](https://github.com/PedroFilipeCruz/open-math-agents/blob/322776e6200eb4b51079bc223be956ced125f320/research/PHASE-II.md), posted 28 November, claims
\[
r_3(N)\le N\exp[-c(\log N)^{1/6}].
\]
It controls both sifted large spectra at threshold τ. The resulting alternative is a cheap rank O(L²/τ²) increment, or a rank O(L⁴) increment with multiplicative gain Ω(1/τ²). Taking τ² proportional to 1/P, for initial log-density P, limits expensive steps to O(P/log P). Total rank becomes O(P⁵/log P), cancelling the existing radius-log factor O(P log P). The stated external Lean endpoints are `two_sifted_spectra`, `rank_ledger`, and `volume_ledger`; they are not an end-to-end formal Roth theorem.

The primary analytic input is [Schoen–Sisask, arXiv:1408.2568](https://arxiv.org/abs/1408.2568), Theorem 5.1 and Proposition 5.3. The latter explicitly permits arbitrary threshold δ, adds O(δ⁻² log(2/ξ)) characters, and gives width proportional to ρνδ²/[d² log(2/ξ)]. Inspection confirmed the required threshold dependence.

Independent checks made here:

- Both sifted sets can be treated on the same old carrier: one lies in a translated regular dilate of the other's carrier. Taking the union of new characters before regularizing adds the two new ranks without doubling the old rank.
- The symmetric kernel `(μ_X ◦ μ_X)^{*11}` follows directly from Theorem 5.1's `11X−11X` almost-periods. It is nonnegative, has mean one, and has Fourier multiplier `|μ̂_X|^22`.
- The two self-energy caps imply total absolute Fourier mass at most 256T by Cauchy–Schwarz. The three-part Fourier split and its numerical constants are consistent; the source does not incorrectly use absolute Fourier mass as a lower bound on a signed signal.
- Schoen–Sisask uses 12-regular Bohr sets, whereas Raghavan uses 100-regular ones. Choosing 12-regular dilates throughout is sufficient: this implies the 100-regular estimates on the latter's smaller permitted dilation range. The existence lemma provides such dilates in the same factor-two interval. This is a constant-level interface repair, not an exponent loss.
- At each iteration, only one candidate Bohr set is chosen. Its width cost is bounded by a constant times the actual log gain times log(2dP). The terminal count only needs at most |G| trivial progressions.

No error was found in this ordinary-proof mechanism at this level of review. Its full analytic chain has not been independently formalized here, and no novelty claim is made for it.

## 3. What the threshold refinement cannot do by itself

The following is an algebraic analysis of the **two quoted cost guarantees**, not an unconditional lower bound on the complexity of all density-increment arguments.

Work in a density range where the current log inverse density is comparable to a large P. Allow different cutoffs τ₁, τ₂ for the two sifted spectra and put K = 1/(τ₁τ₂). The cheap rank bound is proportional to
\[
P^2(\tau_1^{-2}+\tau_2^{-2})\ge2P^2K.
\]
The expensive branch costs P⁴ and guarantees only log gain comparable to log K. For an adversarial choice of branch, a rank budget per unit log gain must therefore accommodate
\[
\max\{P^2K,\ P^4/\log K\}.
\]
Its minimum over K > 1 is of order P⁴/log P. To see the lower bound, if K ≤ P² then the second term is at least P⁴/(2 log P); if K > P² then the first exceeds P⁴. For the matching upper bound take K of order P²/log P. Symmetric cutoffs attain the minimal cheap price for fixed K by AM–GM.

Thus this abstract branch budget alone allows total rank of order P⁵/log P across a log-density range of length comparable to P, followed by the same radius-log cost P log P. It explains the pure power-six final budget and why merely choosing a better cutoff does not force a power below six. A real improvement needs additional information that makes one branch cheaper, forces more gain, or removes some branches for genuine progression-free extremizers.

Concrete unresolved inputs exposed by the public refinement include:

- A uniform cubic rank capture for a suitable authentic sifted witness, preserving at least a fixed amount of the original-set Fourier energy.
- Uniform integrability of the physical sifted convolutions, e.g. an estimate on `E[(g₁−KT)_+ g₂]` for an absolute K, for some legitimate witness choice.
- An efficient alternative when that tail condition fails, charged to a substantially larger gain or a lower-rank structure.

The public note supplies a Singer-difference-set warning against deducing such a tail statement from second moments alone. That warning does not establish failure for witnesses selected from interval extremizers. This distinction is a possible opening, but it is not a proof.

## 4. Why the most tempting resampling shortcut does not close the gap

[Schoen, *On convex equations*, arXiv:2310.09584](https://arxiv.org/html/2310.09584v1), Theorem 9, is a legitimate resampling theorem. Its concluding remarks explicitly identify the difficulty in applying it directly to the Kelley–Meka sifted intersection.

Here is the relevant parameter calculation. If a p-fold sifted intersection has density β roughly α^p, a lack of density increment for the original A only controls a local density γ at approximately the scale α, not β. The improved logarithm in the resampling price is then
\[
\log(\gamma/\beta)\approx(p-1)\log(1/\alpha).
\]
With p of order L, this is still of order L². A modest increment of the sifted intersection gives no fixed multiplicative increment of A. The missing step is a transfer back to A or a reason one can choose shallow sifting.

The proposed O(log²) Bogolyubov–Ruzsa theorem in [arXiv:2311.04125](https://arxiv.org/abs/2311.04125) is explicitly withdrawn, with the reason “Mistake in Lemma 5.1.” It cannot be used as an input.

## 5. Geometric lower frontier and restricted optimality

The last conventional primary lower-bound paper identified here is [Elsholtz–Hunter–Proske–Sauermann, arXiv:2406.12290](https://arxiv.org/abs/2406.12290), with the 7/24 building block. No later arXiv revision was listed. The public Cairn C-58 claim uses density 73/250, below the already checked 3/10 construction from the preceding round. Neither supersedes ρ*.

The most useful newer result is [Deldor14, *EnvelopeCapacity.md*](https://github.com/Deldor14/open-math-agents/blob/316054ec09245c0a212ad74fae08e6df3d0ef1a7/research/erdos142-hinge/EnvelopeCapacity.md). For a prescribed pair of opposite angular intervals E, it gives the maximal measure of a subset supporting a bounded strict midpoint potential as
\[
|E|-\tfrac12\min_v|E\cap(v-E)|.
\]
The original signed section attains that capacity at each height inside its enlarged envelope. Consequently, extra angular components inside the same envelope cannot improve its integrated area. The note credits CubeJerry's signed profile and distinguishes a fixed-height capacity from existence of one bounded potential on the untrimmed whole profile. Its source was read; its independent Lean endpoint was not replayed here.

The fresh three-term brief also reports exact empty-arc LP optima 579/1904 on two fixed rational knot grids, not a global optimum over all height profiles. These are additional negative results for nearby searches, not an obstruction to changing the envelope, the height architecture, or the dimension.

The theta brief's four-term support of density 5/9 concerns r₄, not r₃. Its claimed coefficient cannot be imported as a stronger three-term construction merely because both estimates involve sqrt(log N).

## Recommended next mathematical focus

An actual theta answer still requires matching absolute growth bounds, far beyond regularity of normalized profiles. The strongest concrete opportunity found in this audit is the authentic-witness branch of the upper argument: use the progression-free or extremal hypothesis to constrain the high physical tail or to force a better cost-versus-gain tradeoff. A general entropy-only shortcut has counterexamples, and the public threshold mechanism has already captured the available loglog cancellation.

For a lower-bound project, change the geometric envelope or dimension before investing in more angular subdivisions. Preserve the prior ρ* result as the benchmark, not as a globally optimal torus density.
