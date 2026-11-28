# An authentic sifted-witness tail obstruction

28 November 2026. Ordinary proof with an exact finite computational check. This is a diagnostic for a proposed upper-bound route, not an upper or lower bound for the Roth number. No novelty claim is made for the use of Singer sets.

## Claim and scope

The following hypotheses do **not**, by themselves, imply a uniformly small fixed-cap physical cross-tail:

- A is a genuine three-term-progression-free subset of an odd cyclic group.
- The witnesses are literal intersections of the same two translates of A.
- Every witness pair belongs to an autocorrelation level set above a fixed level T > 1.
- The two separate self-energy bounds are bounded by an absolute multiple of T.
- Witness densities are at least the square of the density of A.

The counterexample works for both the sum-convolution and difference-convolution orientations. Moreover, bad witness tuples have positive limiting probability under the actual p = 2 shift-tuple law weighted by the product of the two intersection densities.

There is a simple rank-one density increment in the example. It therefore does not refute a **structure-or-controlled-tail** alternative, an existence claim for a suitably chosen good witness, or a claim restricted to near-extremizers after easy density increments have been removed.

## 1. Construction

Let q = 3^n with n ≥ 2, m = q+1, and v = q²+q+1 = m²−m+1. Let S ⊂ C_v be a Singer difference set of size m: every nonzero element of C_v has exactly one ordered representation s−t with s,t ∈ S. Such sets exist for every prime power q; see Singer's unnumbered theorem on pp. 380–381 of [*A theorem in finite projective geometry and some applications to number theory*](https://www.ams.org/journals/tran/1938-043-03/S0002-9947-1938-1501951-4/S0002-9947-1938-1501951-4.pdf), Transactions AMS 43 (1938), 377–385, DOI [10.1090/S0002-9947-1938-1501951-4](https://doi.org/10.1090/S0002-9947-1938-1501951-4).

Work in
\[
G=C_{17}\times C_v.
\]
This group is cyclic. Indeed 17 cannot divide q²+q+1: a nonzero root other than 1 would have multiplicative order 3 modulo 17, impossible since 3 does not divide 16, while q = 1 gives 3 rather than zero.

Put
\[
A=(\{1,4\}\times S)\ \cup\ (\{10\}\times(-S)),
\qquad D=\{0\}\times S.
\]
The label set {1,4,10} is AP-free in C₁₇: none of the three pair sums equals twice the remaining element. S and −S are AP-free by uniqueness of their nonzero ordered differences. Every midpoint triple in A projects to a constant label and then to a trivial triple in its fiber, so A is AP-free.

The witnesses are actual common-shift intersections:
\[
D=(A-(1,0))\cap(A-(4,0)).
\]
The label intersections are {0,3,9} ∩ {14,0,6} = {0}; both surviving fibers are S. We take D₁ = D₂ = D. If α = |A|/|G| = 3m/(17v), then dens(D) = α/3 ≥ α² for these q.

## 2. The high-level test and self-energy bounds

Normalize every set indicator μ_B to have uniform mean one, and use normalized group convolution. Define F_S = μ_S ◦ μ_S. The difference-set identity gives exactly
\[
F_S(0)=v/m,\qquad F_S(t)=v/m^2\quad(t\ne0).
\]
With κ = 17/3, the autocorrelation of A satisfies
\[
F_A(0,t)=\kappa F_S(t).
\]
Every difference of two points of D has first coordinate zero. For q ≥ 9,
\[
F_A(x-y)\ge\kappa\frac{v}{m^2}>2\qquad(x,y\in D).
\]
Thus, with the fixed target T = 2, the usual near-certain level-set condition holds with probability **one**, even without its small threshold discount.

Put
\[
E_S=\mathbb E F_S^2
=\frac{v}{m^2}+\frac{(v-1)v}{m^4}
=2-\frac3m+\frac3{m^2}-\frac1{m^3}<2.
\]
Both orientations
\[
g_+=\mu_A*\mu_D,\qquad g_-=\mu_A\circ\mu_D
\]
have second moment κE_S < 34/3. Their common value is exactly the sifted self-energy ⟨F_A,F_D⟩, so all caps of the form ≤256T hold. The high signal at the origin also holds, since κE_S ≥ T.

There is a genuine low-moment discrepancy as well. The six nonzero ordered differences of the label set are distinct. Consequently
\[
\|F_A\|_2^2=\frac{85}{27}E_S>(33/32)^2.
\]
In particular p = 2 supplies the required constant discrepancy; there is no artificially huge p hidden in the construction.

## 3. The tail remains large in both orientations

On label 10, g₊ is κF_S; on labels 1 and 4 it is κ(μ_S*μ_S). Hence the single point (10,0) has g₊ = κv/m. For every fixed K > 0,
\[
\mathbb E(g_+-KT)_+g_+
\ \ge\
\frac1{17v}\left(\kappa\frac vm-KT\right)_+
\kappa\frac vm
\longrightarrow \frac{17}{9}.
\]
For g₋, there are two corresponding autocorrelation spikes, at labels 1 and 4, so
\[
\liminf_{n\to\infty}\mathbb E(g_--KT)_+g_-
\ge\frac{34}{9}.
\]
These limits are positive for every fixed K, whereas T = 2 is fixed. Similarly, the spike contribution to every moment of order 2+δ, δ > 0, grows as a positive constant times q^δ. Thus a uniform higher-moment estimate cannot follow from the listed assumptions either.

There is no sign-convention loophole: both physical orientations are covered. The source motivating this test wrote one convolution orientation after a common reflection; the present construction leaves a large tail whichever common reflection is used.

## 4. The genuine weighted tuple law does not remove the example

Take two independent uniform shifts s₁,s₂ ∈ G and form D(s) = (A+s₁)∩(A+s₂). With both localization scopes equal to G, Raghavan's p = 2 weighted sifting law gives tuple weight proportional to |D(s)|². Translation makes the resulting distribution on the difference d = s₂−s₁ proportional to C_A(d)², where C_A(d) = |A∩(A+d)|.

Write Q₂ = m²+v−1 = 2m²−m. On first-coordinate difference zero, C_A = 3C_S, contributing 9Q₂ to the sum of squares. Each of the six distinct nonzero label differences contributes Q₂: sum and difference convolutions of S have the same squared norm. Therefore
\[
\sum_{d\in G}C_A(d)^2=15Q_2.
\]
The two differences d = (±3,0) give precisely translates of the bad witness D, each with intersection size m. Their combined weighted probability is
\[
\frac{2m^2}{15(2m^2-m)}
=\frac{2m}{15(2m-1)}\longrightarrow\frac1{15}.
\]
The obstruction is therefore not confined to a vanishing-probability tuple under this actual weighted law. An argument averaging a uniformly tiny tail over that law would need to remove the structural branch first.

This probability calculation is specifically for `p = 2`. Raghavan's proof may enlarge `p` by a large absolute constant. At larger `p`, the Singer diagonal increasingly dominates the input moment, and this particular family of bad tuples can become rare under the weighted law. Repeating the same two shifts preserves the bad intersection for every larger `p`, so a statement about **every** literal witness still fails; this does not refute a statement about a suitably selected or typical witness at the enlarged `p`.

## 5. Why the density-increment route survives

Let V = {0}×C_v. This is the kernel of one character of G and is a rank-one Bohr set for a sufficiently small constant radius. Translating A by −(1,0), its relative density on V is m/v. The original relative density is 3m/(17v). Thus the density gain is 17/3, with only one new character and a constant width loss.

A general claim that **every** authentic witness has a controlled tail is false. The sensible remaining statement must instead allow this cheap structural alternative, or select witnesses after showing that such an alternative is unavailable. The sets here are of order sqrt(|G|), far below known large progression-free constructions, so they also do not test genuine interval near-extremality.

## Exact finite verification

`verify_sifted_tail_counterexample.py` constructs the q = 9 Singer set using GF(3^6) and checks all of the finite statements using integers and rational numbers. One resulting set is
\[
S=\{0,8,11,24,28,33,34,70,72,84\}\subset C_{91}.
\]
The group has order 1547, |A| = 30, and |D| = 10. The exact minimum level is 1547/300, self-energy 29393/3000, and squared p = 2 input norm 29393/5400. At K = 8, the two tails are 1067/900 and 1067/450. The weighted bad-tuple probability is 4/57. All assertions passed; the JSON result is saved as `sifted-tail-verification.json`.

This finite check is not the asymptotic proof: the formulas above prove the whole family. It provides an independent check of orientations, normalization, AP-freeness, the literal intersection identity, and weighted sampling arithmetic.
