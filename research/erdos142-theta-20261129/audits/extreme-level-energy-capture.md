# A rigorous extreme-level cubic-rank reduction

**Status.** This is an elementary consequence of Parseval and the classical Chang/Chang–Sanders spectrum theorem. It isolates a regime where the desired cheap density increment already follows. It is not a new upper-bound exponent and does not settle the structure-or-tail alternative in the remaining regime.

The primary source for the local version is Schoen and Sisask, [arXiv:1408.2568](https://arxiv.org/abs/1408.2568), Proposition 5.3. The sifting normalization is Raghavan, [arXiv:2603.27045v3](https://arxiv.org/html/2603.27045v3), Lemmas 4.5–4.6. The public upper-bound mechanism with pure exponent `1/6` is [Pedro Filipe Cruz, PHASE-II.md, pinned source](https://github.com/PedroFilipeCruz/open-math-agents/blob/322776e6200eb4b51079bc223be956ced125f320/research/PHASE-II.md). Those analytic theorems are not re-proved or newly formalized here.

## 1. Precise global lemma

Let `G` be a finite abelian group with normalized counting measure. For a nonempty set `S`, write `μ_S=1_S/dens(S)` and use normalized convolution and Fourier transform. Let `A,D⊂G` be nonempty, and put

\[
\alpha=\operatorname{dens}(A),\quad \beta=\operatorname{dens}(D),\quad
E=\|\mu_A*\mu_D\|_2^2,\quad L_D=\log(2/\beta).
\]

Then `1≤E≤1/α`. For `0<ε<1/4`, a regular Bohr set `U` exists with

\[
\operatorname{rank}(U)\ll\frac{L_D}{\varepsilon\alpha E},\qquad
\operatorname{radius}(U)\gg\frac{\varepsilon^2\alpha E}{L_D},
\]

and

\[
\|\mu_A*\mu_U\|_\infty\ge(1-\varepsilon)^3E. \tag{1}
\]

Thus a translate of `U` has relative `A`-density at least `α(1−ε)^3E`.

### Proof

Write `a(γ)=|μ̂_A(γ)|`, `b(γ)=|μ̂_D(γ)|`, and set `τ²=εαE`. Since `μ_A*μ_D` is nonnegative, has mean one, and is bounded by `1/α`, we have `0<τ²≤ε<1`. Parseval gives

\[
\sum_\gamma a(\gamma)^2b(\gamma)^2=E,\qquad
\sum_\gamma a(\gamma)^2=1/\alpha.
\]

Therefore

\[
\sum_{b<\tau}a^2b^2\le\tau^2\sum_\gamma a^2=\varepsilon E.
\]

The weighted energy on `Spec_τ(D)` is at least `(1−ε)E`. Since `b≤1`, the unweighted `A`-energy there is also at least `(1−ε)E`.

Chang's theorem puts this spectrum in the `{−1,0,1}`-span of `M≪τ^−2L_D` characters. A Bohr set controlling the generators to accuracy `ε/(M+1)` controls every character of the spectrum to accuracy `ε`. Regularizing by a fixed factor preserves this control and gives the stated radius. Consequently `|μ̂_U|≥1−ε` on that spectrum, and

\[
\|\mu_A*\mu_U\|_2^2
\ge(1-\varepsilon)^2\sum_{\operatorname{Spec}_\tau(D)}a^2
\ge(1-\varepsilon)^3E.
\]

A nonnegative mean-one function has second moment at most its maximum. This proves (1).

## 2. What this makes cubic, and its limitation

Suppose `L=2+log(1/α)`, `L_D≤C_0 L²`, and

\[
\alpha E\ge c_0/L. \tag{2}
\]

For fixed `ε,c_0,C_0`, the rank is `O(L³)` and the radius is an inverse polynomial in `L`. If `E≥1+η` for fixed `η>0`, taking `ε≤η/(6(1+η))` gives a density gain at least `1+η/2`.

Condition (2) requires the energy to be within a factor `O(L)` of its maximum possible value `1/α`. A fixed energy gain above one does not imply it. The lemma supplies a structural branch without controlling the physical tail.

In a localized step, write `A'⊂B^1` with relative density `α'` and `β_1=dens(B^1)`. Its ambient density is `α'β_1`; the sifted level is `T=s/β_1`. Thus

\[
\operatorname{dens}(A')T=\alpha's.
\]

Choose the larger of the two actual self-energies `E_i=||μ_A'*μ_D_i||²₂`. Cauchy–Schwarz gives `max(E_1,E_2)≥E g_1g_2`, and the near-certain level test makes the latter at least `(1−2^−10)(1−2^−12)T`. Thus the chosen `E` is bounded below by a factor very close to one times `T`, not merely by an unspecified constant. Condition (2) becomes `α's≳1/L`.

Apply local Chang–Sanders to that sifted set inside its fixed scope. Its relative entropy is `O(L²)`, so the additional rank is `O(L³)` and the extra width loss is polynomial in `d,L`, on top of the inherited scope width. With `ε≤2^−14`, the displayed energy loss, the inherited `1−2^−11` density loss, and `(1−ε)^3` still leave a fixed positive density gain because `s≥1+2^−7`. The carrier and scope hypotheses are the ones already required by the sifting setup.

The unresolved regime is `α's≪1/L`. The available hypotheses permit it, and this argument does not bound how frequently it occurs. Consequently it does not improve the iteration exponent.

## 3. Low tail entropy does not pay the sampling cost

In the global normalization let `g_i=μ_A*μ_{D_i}` and assume

\[
\tau=\mathbb E(g_1-KT)_+g_2\ge\varepsilon T.
\]

Set `R=(g_1−KT)_+`, `m=E R`, `ν=R/m`. Since `g_i≤1/α`,

\[
m\ge\alpha\tau\ge\varepsilon\alpha T,\qquad
\|\nu\|_\infty\le\frac1{\alpha m}\le\frac1{\varepsilon\alpha^2T}.
\]

For `T≥1`, this yields

\[
\mathbb E\nu\log\nu\le 2\log(1/\alpha)+\log(1/\varepsilon).
\]

Thus a bad cross-tail normalizes to a distribution of only `O(L)` entropy deficit. However the bounded test `αR≤1` has correlation only `ατ≥εαT` with `g_2`. A bounded-test sampling theorem at this absolute accuracy can cost `(αT)^−2`. In the unresolved regime this is not a polynomially controlled saving. The entropy calculation is a diagnostic, not a cheap-structure proof. A useful theorem must convert the tail into structured `A`-energy using additional information.

## 4. Exact posterior identities for witness selection

For whole-group scopes let

\[
D_{\mathbf s}=\bigcap_{j=1}^p(A-s_j),\quad
\beta_{\mathbf s}=\operatorname{dens}(D_{\mathbf s}),\quad
M_p=\mathbb E(\mu_A\circ\mu_A)^p.
\]

Then `E_s β_s²=α^(2p)M_p`. Weight shift tuples by `β_s²`, giving the probability law `P_p`. For a nonempty witness set

\[
g_{\mathbf s}(y)=
\frac{\mathbb E_x1_{D_{\mathbf s}}(x)1_A(x+y)}
{\alpha\beta_{\mathbf s}}.
\]

Appending a shift gives

\[
\beta_{(\mathbf s,y)}=\alpha\beta_{\mathbf s}g_{\mathbf s}(y),
\]

and hence

\[
\mathbb E_{\mathbf s\sim P_p}\mathbb E_y g_{\mathbf s}(y)^2
=M_{p+1}/M_p.
\]

More precisely,

\[
P_{p+1}(\mathbf s,y)=P_p(\mathbf s)
\frac{g_{\mathbf s}(y)^2}{|G|}\frac{M_p}{M_{p+1}}.
\]

These are expansions of the existing weighted sifting identity, not a new analytic theorem. They explain why a typical-witness counterexample at `p=2` need not persist after enlarging `p`: the new shift is square-biased, and the old tuple is reweighted by its physical second moment. A controlled-tail selection theorem or a cheap-structure conclusion from this process remains unproved.
