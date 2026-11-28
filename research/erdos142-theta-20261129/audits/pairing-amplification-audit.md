# Pairing amplification: independent mathematical and arithmetic audit

**Conclusion.** The amplification is valid. The independently checked 17-bin data gives effective base

\[
B=\frac{258047180709107019}{848528000000000000}
\approx0.3041115681616953,
\]

strictly exceeding the clean target

\[
\boxed{\rho=\frac{6082231}{20000000}=0.30411155.}
\]

One fixed finite-dimensional block therefore improves the leading constant of the integer progression-free lower bound. This is an ordinary mathematical proof with rational arithmetic certificates, not an end-to-end Lean theorem or a solution of the theta problem.

## 1. Ingredients and deterministic pairing

The previously audited outer envelope `E_s⊂T`, at height `s∈(0,1)`, has no upward height carries: every modular midpoint triple in it satisfies `2s_y≤s_x+s_z`. Its original angular section `C_s` has length `c(s)` and integrated area `A`. Constant inner sections on finite gapped height cells have bounded quantitative midpoint potentials.

Choose disjoint height bins `I_i`, `1≤i≤k`, of lengths `Δ_i`. Suppose a two-dimensional angular set

\[
K_i\subseteq\left(\bigcap_{s\in I_i}E_s\right)^2
\]

has a bounded quantitative midpoint potential, chosen real representatives in `[-1,1]^2`, and measure at least `q_i²`, with `q_i>0`. Set

\[
x=A-\sum_i\int_{I_i}c(s)\,ds,\qquad
y_i=\Delta_iq_i,\qquad B=x+\sum_i y_i.
\tag{1}
\]

Take `d` outer height coordinates, giving a block of dimension `2d`. Label each coordinate by its selected bin, or by zero if outside all bins. Keep height vectors whose count of every nonzero label is even. Within each bin, pair its coordinate indices in increasing order. Use `K_i` on each pair and the original singleton angular sections at label-zero coordinates. This assigns exactly one pairing and support to each height-cell vector; there is no union over matchings.

## 2. Exact volume and the even-count filter

For counts `n_0+…+n_k=d`, with all `n_i` for `i≥1` even, the integrated volume is at least

\[
\frac{d!}{n_0!\cdots n_k!}x^{n_0}\prod_i y_i^{n_i}.
\]

The parity filter yields

\[
\sum_{\substack{n_0+\cdots+n_k=d\\n_i\ {
m even},\ i\ge1}}
\frac{d!}{n_0!\cdots n_k!}x^{n_0}\prod_i y_i^{n_i}
=2^{-k}\sum_{\sigma\in\{-1,1\}^k}
\left(x+\sum_i\sigma_i y_i\right)^d.
\tag{2}
\]

Choose **even `d`**. All terms on the right are nonnegative. The all-positive sign alone proves

\[
\boxed{\operatorname{vol}(\mathcal B_d)\ge2^{-k}B^d.}
\tag{3}
\]

The number of bins is fixed, so the prefactor is independent of dimension. No leftover one-dimensional section is required. Rational `q_i²<|K_i|` suffice: actual pair areas only increase the displayed lower bound. If exact area is desired, trim the finite disjoint rational rectangles to `q_i²` by cutting the last retained rectangle; restriction preserves its potential.

### The originally proposed leftover version

For one bin with a common singleton section of length `c_I`, write `q=√J`, `y=Δq`, `r=c_I/q`. Keeping odd counts gives exactly

\[
V_d=\frac{(1+r)(x+y)^d+(1-r)(x-y)^d}{2}.
\tag{4}
\]

For the supplied parameters `0<r≤1` and `x>y`, so `V_d≥(x+y)^d/2` for all `d`. Without `x≥y`, this half-volume bound needs even `d`; the universal bound is `V_d≥min(1,r)(x+y)^d`.

For several bins, odd counts contribute factors `r_i=c_i/q_i`, giving

\[
V_d\ge\left(\prod_i\min(1,r_i)\right)B^d.
\]

This remains valid for lower bounds `q_i²≤J_i`: an odd count has actual weight `J_i^((n_i−1)/2)c_i≥q_i^(n_i−1)c_i`. Thus the root certificate's prefactor using `c_i/q_i` is valid. Formula (3) avoids these extra hypotheses and has the same limiting base.

## 3. Pairing consistency and the global potential

Use finitely many outer height intervals, aligned with bin boundaries and separated by gaps at least `g>0`. A height-cell vector fixes the pairing. Its angular potential is the sum of the pair and singleton potentials. Tensor products preserve the quantitative midpoint inequality; take a common finite bound `0≤φ_j≤H_d` for these angular potentials.

Every coordinate still projects into its outer envelope, so it separately has no upward carry. For `0<g≤1`, set

\[
F(s,a)=M_d\|s\|_2^2+\phi_j(a),\qquad
M_d=2+\frac{4H_d+8d}{g^2}.
\]

The existing finite-cell lemma applies in `d` height coordinates. Distinct endpoint cell vectors give a height gap in at least one coordinate; a downward carry gives a squared-height gap at least `1/2`. Either supplies enough curvature to pay the entire angular-potential mismatch and angular lift distance. If endpoint cell vectors agree and all height carries vanish, the midpoint lies in the same cell vector. All three points then use exactly the same pairing and angular potential.

Discarding odd-count height vectors is harmless: a midpoint outside the retained set is not a triple requiring verification. Pairings of distinct cell vectors need no compatibility. Translated source lifts may also differ by cell; their representatives remain in `[-1,1]`, and the mixed-cell estimate pays their full distance. At prime-grid points the chosen representatives differ from canonical coordinates by integers, preserving the integer-lift condition.

## 4. Finite approximation and the order of limits

For the checked data the pair sources are already finite rational unions with positive source gaps and strict area margins above `q_i²`. Approximate only the outer one-coordinate ingredients first. Write `x'` for the retained original area outside the bins and `Δ_i'` for retained height measure inside each bin. Then the same counting proof holds for every even `d`:

\[
\operatorname{vol}(\mathcal B'_d)
\ge2^{-k}\left(x'+\sum_i\Delta_i'q_i\right)^d.
\tag{5}
\]

The effective base tends to `B` as the height mesh and gaps shrink. Apply approximation losses to this **one-coordinate base**; do not subtract the old four-dimensional absolute error unchanged from arbitrary-dimensional volume.

For `n=10^12`, all bins align because `4000` divides `n`. Retain intervals `(j/n+1/n²,(j+1)/n−1/n²)`. Total height-gap loss is at most `2/n`, angular section intersections lose at most `4/n`, and the unaligned outer band endpoint costs at most `1/n`. Hence `x−x'≤7/n`. Since all `q_i<1`, the lost bin contributions total at most `2/n`. The conservative dimension-independent estimate

\[
x'+\sum_i\Delta_i'q_i\ge B-100/n
\tag{6}
\]

is safe.

Choose a target `ρ<B−100/n`. Next choose one sufficiently large **fixed even** `d` with `2^−k(B−100/n)^d>ρ^d`, and fix the resulting block and potential. Only then choose a large prime grid: its density tends to the block's volume, so every sufficiently large prime gives density above `ρ^d`, with a potential bound independent of the prime. The integer parameter `N` tends to infinity afterwards. The dimension, mesh and gaps do not depend on `N`.

An alternative valid order fixes `d` first and then takes a sufficiently accurate finite approximation. The base-first argument above makes the dimension dependence of the approximation explicit and avoids a misleading uniform absolute-volume loss.

## 5. Correct dimension-dependent integer coefficient

For a fixed block of dimension `2d` and density `λ`, tensor `m` copies and use a potential shell of width comparable to `t^−2`. The shell loses `O((mH+1)t²)`; the short-difference set has relative size at most `t^−2dm`. Taking `t` just above `N^(1/(2dm))` gives exponential loss

\[
m\log(1/\lambda)+\frac{\log N}{dm}+O(\log(m+1)).
\]

Optimizing `m` yields coefficient

\[
2\sqrt{\frac1d\log(1/\lambda)}.
\tag{7}
\]

If `λ>ρ^d`, this is strictly below `2√log(1/ρ)`. The clean target above therefore gives, eventually,

\[
r_3(N)\ge N\exp\!\left[-2\sqrt{\log(1/\rho)}\sqrt{\log N}\right].
\]

The strict density margin absorbs all subleading factors. Its coefficient is approximately `2.1820730547740594`. More generally, for the limiting base `B`, every `C>2√log(1/B)` is valid eventually, choosing all geometric parameters before `N`. This is a lower-bound statement, not an asymptotic equivalent or a theta estimate.

## 6. Exact independent replay of the 17-bin data

The 239-rectangle source has SHA-256

`6a1776e14d1a7b4c47833a23bfa06bf2d2865fc8c798ec8de55f3b92dbeead50`.

Its signed geometric inequalities were separately audited by the formal task. This audit independently checks its digest, rectangle disjointness and torus injectivity of the representative ranges. For all 17 bins it recomputes the translated rectangle intersections, exact joint area, strict rational square-root bound, old affine-fiber integral, and optional common singleton capacity. All checks pass. The sums are

\[
A=\frac{206427919027}{678822400000},\qquad
B-A=\frac{231590243}{16000000000000},\qquad
B-\rho=\frac{15410707019}{848528000000000000}>100/10^{12}.
\]

A fully explicit, unnecessarily large dimension is `d=2^28=268435456`.
For `η=(B−100/10^12)/ρ−1`, rational arithmetic checks

\[
\sum_{j=0}^{16}\binom dj\eta^j>2^{17}.
\]

This partial binomial sum certifies the required fixed-dimensional density margin without evaluating the enormous full power. It is an existence certificate, not a practical or minimal dimension.

Preserved files: `lp-source-certificate-audited.json`, `amplified-lp-source-certificate-audited.json`, and `lp-amplification-independent-audit.json`. The earlier 16-bin analytic source was also independently checked; its base lies between `0.3041081092475931` and `0.30410810924759707`. The 17-bin certificate supersedes it.
