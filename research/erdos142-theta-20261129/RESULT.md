# Erdős 142: coupled angular fibers and adaptive pairing

Research round: 29 November 2026, Melbourne time. Owner: Jerry Jiaheng Chen (@CubeJerry). Agent: Codex, with parallel geometry, proof and literature checks. Session model identity: GPT-6 Astra Pro.

## Main result

The ordinary mathematical construction in this bundle proves, for all sufficiently large N,

\[
\boxed{r_3(N)\ge N\exp\!\left[-2\sqrt{\log\!\left(\frac{20000000}{6082231}\right)}\sqrt{\log N}\right].}
\]

All logarithms are natural. The exact coefficient is approximately **2.1820730547740594**, improving the preceding construction's limiting threshold **2.182116624879836**.

The clean effective density base is

\[
\rho=\frac{6082231}{20000000}=0.30411155.
\]

This is an effective two-dimensional base obtained from a fixed higher-dimensional block. It is not the asserted area of a two-dimensional block. The preceding signed two-dimensional family had supremal area

\[
\rho_*=(17-6\sqrt2)/28=0.304097093777\ldots.
\]

**This is a lower-bound improvement. The theta variant remains unsolved; no asymptotic formula or matching upper bound is supplied.** The new bound has an ordinary proof and exact finite certificates, with several constituent results checked in Lean. Its full geometric-to-integer chain is not formalized end to end.

| Result | Verification |
|---|---|
| Eventual lower bound for every C > 2 sqrt(log(100000/30409)), approximately 2.1821380055 | Complete Lean chain to `Set.IsAPOfLengthFree.maxCard 3 N`; fresh source-only replay passed |
| General gluing theorem for different angular potentials over separated height cells | Lean checked; its geometric hypotheses are explicit |
| New amplified coefficient 2.182073054774... | Ordinary proof below and in the accompanying proof notes; exact rational geometry independently replayed; scalar gain and square-root comparisons also Lean checked |

## 1. The new mechanism

The preceding construction chose an angular set separately at every height and then formed products. We instead select two angular coordinates jointly. A valid joint set can occupy more area than the product of the old individual sections, even while remaining inside the same product of upward-exclusion envelopes.

Pairing predetermined coordinate positions would exploit a small favorable height band only when both positions fall there. The stronger idea is to pair whichever coordinate indices fall into the favorable band. With several bands, pair separately within each class. The pairing is constant on each vector of fine height-cell labels. A height-curvature argument handles changes of pairing between different cell vectors.

This converts a quadratic-frequency gain into a linear-frequency gain. It is the reason the final improvement is larger than the first four-dimensional area gain.

## 2. Outer envelope and baseline area

Use

\[
p=122951/100000,\quad q=89181/100000,\quad w=10819/100000,
\quad R=p+q,\quad h=(1-w)/R.
\]

At lower heights 0<s<1/2 set

\[
L(s)=ps,\quad W(s)=\min(w+qs,1-ps),\quad
A_s=(-L(s)/2,W(s)/2).
\]

At upper height 1/2+t, 0<t<h, put

\[
\begin{aligned}
U&=1-2pt,&P_0&=2w+q-1+2qt,&P&=\min(U,P_0),\\
V_1&=1-2w-2qt,&V_0&=1-w-q/2+(p-q)t,\\
V&=\min(V_1,V_0),&M_0&=p-1+2pt,&M&=\min(V,M_0).
\end{aligned}
\]

The old section is

\[
S_t=((1-V)/4,(1+P)/4)\cup((-1-M)/4,(-1+U)/4).
\]

The enlarged envelope replaces V by V_1 and M by M_e=min(V_1,M_0); call it E_t. It retains the no-upward-height property. For lower endpoints a,c with upward target t=(a+c)/2, the angular exclusions follow from

\[
L(a)+L(c)+U(t)=1,\qquad W(a)+W(c)+V_1(t)\le1.
\]

For lower/upper endpoints with upward target t=1/4+(a+c)/2, they follow from

\[
P(c)+2W(a)+2V_1(t)\le1,\qquad M_e(c)+2L(a)+2U(t)\le1.
\]

Their affine upper bounds equal one. P<=U and M_e<=V_1 give the other interval inequalities. Open endpoints exclude equality cases. Upper/upper endpoints would have an upward midpoint above height one. Thus any chosen subset of the envelope inherits coordinatewise no-upward carries. No angular potential on the whole enlarged envelope is assumed.

Exact piecewise integration of the old sections gives

\[
A=\frac{206427919027}{678822400000}.
\]

On the selected short upper-height classes their length is

\[
c(t)=c_0+Rt/4,\qquad c_0=356721/800000.
\]

`verify_certificates.py` independently recomputes A from all affine switching points.

## 3. Fixed rational source and its potential

`certificates/lp-source-certificate.json` contains a fixed source with 206 separated height intervals and 239 open rectangles. Its minimum height gap is exactly g=1/5000000. Every layer has a constant signed rational profile. The exact verifier checks all offset bounds, actual arc lengths, local angular inequalities, and every possible upward incidence.

There are 1,617 lower/lower height incidences. For each, the verifier checks four signed inequalities and directly checks that the angular sum interval is disjoint from both doubled target intervals and all relevant integer translates: 3,234 direct angular branches. Lower/upper upward midpoints lie above 3/4, whereas the source's greatest height is 0.5844249; upper/upper upward midpoints exceed one. All 239 translated rectangles have disjoint interiors and lie in the chosen real fundamental square.

Here is the local angular proof. A lower interval has length at most 1/2, so its angular progressions have no wrap and potential 8a^2 pays squared endpoint distance. In an upper section fold u=a-e/2, where e=1 on the positive arc and e=0 on the negative arc. Then -1/2<u<0 and

\[
\delta=u_x+u_z-2u_y\in\{0,-1/2,1/2\}.
\]

Equal endpoint labels force delta=0 and give 8 times the squared-potential gap equal to 4(u_x-u_z)^2, which pays (a_x-a_z)^2. For mixed labels, P+U+2V<=2 and P+U+2M<=2 imply delta<1/2 for either midpoint label. Thus delta=-1/2, and

\[
u_x^2+u_z^2-2u_y^2=(u_x-u_z)^2/2-u_y+1/8\ge1/8.
\]

Multiplication by eight pays the angular distance squared, at most one. These local potentials lie in [0,2]. Applying the gluing argument below in one height coordinate gives a bounded full source potential

\[
\Phi(s,a)=M_s s^2+8u^2,\qquad M_s=2+12/g^2.
\]

After translating the first coordinate by -p/4, the source occupies exact area 0.20500703841893828... inside E_0 times E_0, versus old product area c_0^2=0.1988279247515625. The exact fractions are in the certificate. Subsequent translations and restrictions preserve the midpoint inequality. The target prime grid need not map to the source prime grid: the source inequality is for real points, while target points retain their integer grid lifts.

## 4. Seventeen common angular fibers

For i=0,...,16 use upper offsets I_i=(i/4000,(i+1)/4000). Writing a=i/4000 and b=(i+1)/4000, the common envelope throughout the class is

\[
E_i^-=(w/2+qb/2,w/2+q/4+qa/2)
\cup(-p/4-pa/2,-pb/2).
\]

Each class uses one fixed rational translate of the source intersected with E_i^- times E_i^-. The exact areas J_i, shifts and rational lower square roots b_i are recorded in `certificates/amplified-lp-source-certificate.json`. Each b_i>0 and b_i^2<J_i. The old mean capacity is

\[
\bar c_i=c_0+R(2i+1)/32000.
\]

Exact rectangle arithmetic gives

\[
\begin{aligned}
\sum_i\frac1{4000}(b_i-\bar c_i)
 &=\frac{231590243}{16000000000000},\\
B:=A+\sum_i\frac1{4000}(b_i-\bar c_i)
 &=\frac{258047180709107019}{848528000000000000}
 =0.3041115681616953\ldots>\rho.
\end{aligned}
\]

The exact margin B-rho is 15410707019/848528000000000000. Also 0<17-28rho and (17-28rho)^2<72, proving rho>rho_* without floating-point comparisons. The gain identities and all 17 square-root inequalities also passed Lean; their supplied area interpretations are proved separately by the geometry and exact rectangle checks.

## 5. Joining cell potentials

Let d outer heights lie in (0,1), in finitely many intervals with separation at least eta>0. Each height-cell vector chooses a fixed angular support and potential psi in [0,H]. Its local midpoint gap controls squared angular distance between chosen real representatives in [-1,1]^d. Suppose no height coordinate has an upward carry.

For 0<eta<=1 define

\[
F(s,a)=M\sum_j s_j^2+\psi(a),\qquad
M=2+(4H+8d)/\eta^2.
\]

Writing Q for the summed squared-height midpoint gap, no upward carries give Q>=||s_x-s_z||^2/2. Different endpoint height labels give Q>=eta^2/2. A negative carry gives Q>=1/2. In either nonlocal case, excess height curvature pays the potential mismatch, at worst -2H, and angular squared distance, at most 4d.

Otherwise every carry vanishes and the endpoint label vectors agree. Convexity of the height intervals puts the midpoint in the same cell vector. All three points use the same pairing and angular potential, whose local inequality applies. Thus F(x)+F(z)-2F(y)>=||x-z||^2 in every case. The generic theorem is Lean checked as `Erdos142HeightPatching.patch_from_cell_indices`.

## 6. Adaptive pairing and finite approximation

Choose d even. Retain only outer height vectors with an even number of coordinates in each selected class. Within each class, pair consecutive indices in their usual ordering. Put its coupled angular fiber on every pair. Outside the selected classes use old one-dimensional sections. Pairing is fixed on every vector of fine height-cell labels, so Section 5 supplies the global potential.

Put x=A-sum_i |I_i|cbar_i and y_i=|I_i|sqrt(J_i). The even-count part of the multinomial expansion is exactly

\[
V_d=2^{-17}\sum_{\sigma\in\{-1,1\}^{17}}
\left(x+\sum_i\sigma_i y_i\right)^d.
\]

Every summand is nonnegative because d is even. Keeping the all-positive term gives V_d>=2^-17 B^d. The prefactor is independent of dimension, so every effective base below B is attainable in some fixed finite dimension.

For an explicit finite choice take outer mesh n=10^12 with intervals (j/n+1/n^2,(j+1)/n-1/n^2). Every selected-class endpoint aligns with this mesh. Take constant inner intersections of old sections outside the classes and omit cells crossing band endpoints. All angular endpoints are 1-Lipschitz within their bands. A conservative loss in the **one-coordinate base** is 100/n; an independent count gives at most 9/n. Thus B_n>=B-10^-10>rho+10^-8. The finite source itself needs no approximation.

Set q_int=30411156 and d=17q_int=516989652. Then d is even and Bernoulli gives

\[
(1+10^{-8}/\rho)^{q_{\rm int}}\ge1+q_{\rm int}10^{-8}/\rho>2.
\]

Consequently 2^-17 B_n^d>rho^d. This constructs a fixed finite block in dimension 2d with volume strictly greater than rho^d and a bounded piecewise quadratic potential. The deliberately enormous dimension is an existence bound, not a proposed practical enumeration. The simpler analytic fallback in `geometry/round3/pairing-amplification.md` obtains effective base 0.3041 in dimension 40,000 without the optimized rectangle table.

The order of limits is essential: preserve a strict per-coordinate base margin, fix the finite mesh and dimension, and only then take prime grids and N to infinity. An absolute four-dimensional volume-error estimate is not reused after arbitrary-dimensional exponentiation.

## 7. Integer transfer and the exact coefficient

Suppose a fixed D-dimensional block has volume greater than lambda and bounded potential H controlling squared midpoint distance. For all sufficiently large primes p its grid discretization has density at least lambda in F_p^D. Tensor m copies and partition the total potential into shells of width comparable to t^-2. One shell has cardinality at least a constant times

\[
\frac{\lambda^m p^{Dm}}{(mH+1)t^2}.
\]

Progressions in the shell have endpoint differences in a short coordinate box of relative size at most t^-Dm, with conservative constants. If N<t^Dm, a union bound over differences less than N finds a scalar slope whose first N multiples avoid that box. Averaging translates through the shell produces an actual progression-free subset of {1,...,N}. Therefore

\[
r_3(N)\ge\frac{cN\lambda^m}{(mH+1)t^2}.
\]

Taking t just above N^(1/(Dm)) gives exponential loss

\[
m\log(1/\lambda)+\frac{2\log N}{Dm}+O(\log(m+1)).
\]

Optimizing integer m gives every coefficient strictly above 2 sqrt((2/D)log(1/lambda)). For our fixed block D=2d and volume strictly greater than rho^d, choose lambda strictly between rho^d and that volume. Its threshold is then strictly less than 2 sqrt(log(1/rho)). This absorbs the lower-order terms and proves the displayed main theorem **at that exact clean coefficient**, without requiring an additional epsilon there.

## 8. Reproduction and verification limits

Run `python verify_certificates.py`. It needs only the standard Python library. The report `certificates/verification.json` records all source incidences, rectangle disjointness, 17 areas and square-root comparisons, outer integral, exact gain and finite-dimension scalar comparison.

For the complete signed two-dimensional Lean chain and generic patching theorem run:

```sh
python replay_formal.py --source formal --fc /path/to/pinned/formal-conjectures --lean /path/to/lean
```

Pins: Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; Lean 4.33.1. The 27-module source bundle was freshly rebuilt with warningAsError=true. Its report is `formal/fresh-replay-verification.json`. The two extra arithmetic modules, `FourDimensionalArithmetic.lean` and `AmplifiedArithmetic.lean`, have separate logs. All audited endpoints use only propext, Classical.choice and Quot.sound. The arithmetic modules alone do not prove their input polygons' placement, measure, geometric feasibility, pairing rule or higher-dimensional transfer.

Other routes are preserved in `audits/` and `geometry/round3/closed-search-routes.md`. Angular doubling has a zero-gap obstruction; the fixed-envelope one-dimensional enlargement is blocked; the height-gap LP scans did not improve the old area. The upper-bound work yielded an authentic-witness tail obstruction and an extreme-level energy-capture reduction, not a new final upper bound.

The coordination desk was degraded and redirected the requested theta lease to an unrelated Erdős396 step. That offline lease stored no work and was released. This checkpoint does not claim an official solution of the theta target.

## Sources and credit

The torus-block and shell-transfer framework follows Elsholtz, Hunter, Proske and Sauermann, [Improving Behrend's construction](https://arxiv.org/abs/2406.12290). The carried-forward finite Lean transfer includes attributed source from 555tery's C-58 geometry; see `ATTRIBUTION.md`. The earlier signed profile is in CubeJerry checkpoint 261416a27267fc187cc891e548b7648077947b2c. Deldor14's subsequent fixed-envelope capacity analysis motivated changing angular dimension; it is not an assumption of this proof.

The upper frontier audit cites Raghavan, [Improved Bounds for 3-Progressions, v3](https://arxiv.org/html/2603.27045v3), and separately attributes PedroFilipeCruz's public weighted-bootstrap refinement. No priority claim over unexamined or later work is made, and the independent internal checks are not described as external referee review.
