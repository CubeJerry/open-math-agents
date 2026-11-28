# Independent audit of the coupled angular-fiber construction

**Status.** This is an ordinary mathematical audit, not a Lean theorem. The
coupled fiber gives a strict improvement on the square of the previously
optimized two-dimensional block. It does not determine the order of
`r_3(N)`, and does not solve the theta variant of Erdős142.

The geometric discovery and polygon implementation are due to the parallel
asymptotic task. This note checks the wider parameter regime, exact areas,
finite-cell patching, and the dimension-dependent integer-transfer constant.

## 1. The signed source family really permits the new parameters

Let `0≤p,q≤2`, `0≤w≤1`, `p+q>0`, and

\[
h=\frac{1-w}{p+q}\le\frac12.
\]

Use lower widths `L(s)=ps`, `W(s)=min(w+qs,1−ps)` on `0<s<1/2`.
On `0<t<h` use

\[
\begin{aligned}
U&=1-2pt,&P_0&=2w+q-1+2qt,&P&=\min(U,P_0),\\
V_1&=1-2w-2qt,&V_0&=1-w-q/2+(p-q)t,&V&=\min(V_1,V_0),\\
M_0&=p-1+2pt,&&&M&=\min(V,M_0).
\end{aligned}
\]

These are the signed profiles from the earlier construction, without imposing
the former order of their switching points. Every actual upper interval has
nonnegative length. Indeed, `P+V` is the minimum of

\[
\begin{aligned}
U+V_1&=2(1-w-(p+q)t),\\
U+V_0&=2-w-q/2-(p+q)t,\\
P_0+V_1&=q,\\
P_0+V_0&=w+q/2+(p+q)t.
\end{aligned}
\]

The first is nonnegative by `t≤h`; the second is at least `1−q/2`;
the others are visibly nonnegative. Likewise `U+M` is the minimum of
`U+V_1`, `U+V_0`, and `U+M_0=p`.

All six signed widths lie in `[-1,1]`. For the lower widths this follows from
`p≤2`, `0≤s≤1/2`, and `0≤W≤1−ps`. For the upper ones:

- `−1≤U≤1` follows from `ph≤1`.
- `P_0≥−1`, so `P≥−1`, while `P≤U≤1`.
- `−1≤V_1≤1`, since `w+qt≤w+qh≤1`.
- `V_0≥−1`: if `p≥q` its minimum is at zero, where it is
  `1−w−q/2≥−1`; if `p<q`, its minimum is at `h`, where it is
  `2p(1−w)/(p+q)−q/2≥−1`.
- `M_0≥p−1≥−1`, and `M≤V≤V_1≤1`.

The local inequalities hold because
`P+U+2V≤P_0+U+2V_0=2` and `M≤V`. The lower/lower and lower/upper
upward exclusions use only

\[
W(s)\le w+qs,\qquad P\le P_0,\qquad V\le V_1,
\qquad M\le M_0,\qquad P\le U,\qquad M\le V.
\]

The affine identities in the signed-continuation proof therefore apply
throughout this larger parameter box. No equality `W(s)=w+qs` is needed.
Consequently finite, gapped, constant-cell inner approximations have the same
bounded Jensen potential as before.

In particular the inner source parameters

\[
(p,q,w)=\left(\frac38,\frac32,\frac{49}{64}\right),
\qquad h=\frac18,
\]

are admissible. Negative nominal widths do not make these actual intervals
invalid.

## 2. Exact gain at a single fiber

For an outer upper offset `t`, leave the upward-exclusion envelope untrimmed:

\[
E_t=\left(\frac{1-V_1(t)}4,\frac{1+P(t)}4\right)
\cup
\left(\frac{-1-M_e(t)}4,\frac{-1+U(t)}4\right),
\qquad M_e=\min(V_1,M_0).
\]

This envelope retains all upward exclusions; it need not itself have a
within-fiber potential. At outer parameters `(69/56,25/28,3/28)` and `t=0`,

\[
E_0=(3/56,31/112)\cup(-69/224,0).
\]

The old trimmed fiber has length `25/56`. Translate the valid two-dimensional
source of Section 1 by `−(39/128,7/32)` on the torus and intersect it with
`E_0×E_0`. The resulting six convex polygons have disjoint interiors and area

\[
\frac{2623233}{12845056}
=\left(\frac{25}{56}\right)^2
+\frac{63233}{12845056}.
\]

The polygon coordinates in
`analysis-asymptotic/round3/exact-product-fiber.json` were independently
summed with the rational shoelace formula. The rational clipping code was
also replayed, and every pair of reported pieces has intersection area zero.

The source initially denotes a continuous profile. Before assigning a
bounded potential, replace it by a finite gapped inner approximation and
then intersect with the envelope rectangles. Its area tends to the displayed
one. Restricting a set preserves its existing Jensen inequality.

## 3. An explicit positive height square

A gain at a single height has zero four-dimensional measure. The following
fully rational benchmark verifies that a common fiber works over a square
of positive area.

Choose

\[
\begin{gathered}
r=\frac{53033}{25000},\quad
p=\frac{5r-2}{7}=\frac{43033}{35000},\quad
q=\frac{2(r+1)}7=\frac{78033}{87500},\quad
w=\frac{5-2r}7=\frac{9467}{87500},\\
\delta=\frac1{350}.
\end{gathered}
\]

On `0≤t≤δ`, each positive envelope interval translates to the right with
velocity `q/2`, and each negative interval translates to the left with
velocity `p/2`. Thus `E_common=E_0∩E_δ` is contained in every `E_t`.
Intersect the same translated source with `E_common×E_common` and call its
area `J`. Exact clipping gives

\[
J=\frac{47285699727416827}{235200000000000000}.
\]

The outer two-dimensional block area is

\[
A=\frac{5644513411}{18561550000}.
\]

Throughout this small height interval the old trimmed fiber length is
`c(t)=q/2+rt/4`. Replacing its product fibers over the square `[0,δ]^2`
with the common coupled fiber gives limiting four-dimensional volume

\[
\begin{aligned}
V&=A^2+\delta^2J-
       \left(\frac{q\delta}{2}+\frac{r\delta^2}{8}\right)^2\\
 &=A^2+\frac{72397615784591}{5762400000000000000000}\\
 &=\frac{1498719612291172975418047737599}
          {16206744750453600000000000000000}.
\end{aligned}
\]

In particular `V>R²`, where

\[
R=\frac{30409711}{100000000}.
\]

The exact positive margin is

\[
V-R^2=
\frac{43712452024363597025039}
     {16206744750453600000000000000000}.
\]

Moreover `0<17−28R` and `(17−28R)²<72`, proving without floating-point
arithmetic that

\[
R>\frac{17-6\sqrt2}{28}=\rho_*.
\]

Numerically `sqrt(V)≈0.304097114434729`; this numerical value is descriptive,
not the proof of the comparison. The strict rational margin permits all
finite-cell, gap, boundary, and prime-grid losses to be chosen small enough
to obtain density above `R²`.

## 4. Finite-cell patching lemma

Here is the exact mechanism needed when the angular potential differs from
one outer height box to another. Let the outer height vector have `d`
coordinates in `(0,1)`, partitioned into finitely many rectangular cells with
gap at least `g`, where `0<g≤1`. Every cell has a fixed angular fiber on
`T^d`, chosen real representatives in `[-1,1]^d`, and a potential
`0≤φ_i≤H`. Within that cell's fiber, assume the torus midpoint inequality
controls the squared distance between those chosen angular representatives.

Assume all allowed triples obey the coordinatewise no-up condition

\[
s_{y,j}\le(s_{x,j}+s_{z,j})/2.
\]

Set

\[
F(s,a)=M\|s\|_2^2+\phi_i(a),\qquad
M=2+\frac{4H+8d}{g^2}.
\]

Then every allowed torus progression satisfies the full inequality

\[
\|s_x-s_z\|_2^2+\|a_x-a_z\|_2^2
\le F(x)+F(z)-2F(y),
\]

where the angular difference uses the representatives assigned to the
respective cells.

To prove this, write

\[
Q=\|s_x\|_2^2+\|s_z\|_2^2-2\|s_y\|_2^2
\ge\tfrac12\|s_x-s_z\|_2^2.
\]

If the endpoint cells differ, one coordinate has endpoint separation at
least `g`, so `Q≥g²/2`. If the endpoints are in the same cell but some
height coordinate wraps downward, that coordinate has midpoint
`(s_x+s_z)/2−1/2`, and contributes at least `1/2` beyond a nonnegative
quantity. Hence again `Q≥g²/2`. In either case, use
`φ_x+φ_z−2φ_y≥−2H` and `||a_x−a_z||²≤4d`:

\[
MQ-2H\ge \|s_x-s_z\|^2+(M-2)g^2/2-2H
=\|s_x-s_z\|^2+4d.
\]

In the remaining case, both endpoint heights are in the same cell and all
height midpoints are ordinary. Convexity of the rectangular cell puts the
midpoint there too. Its own angular potential supplies the angular part;
`M≥2` supplies the height part.

For the present construction `d=2`. Every fiber lies inside the product of
the outer envelopes, so the original coordinatewise LL/LH argument gives
the no-up hypothesis. Outside the selected square use the ordinary product
fibers. Inside it use one fixed translated inner source approximation.
Restrict all fibers to the intersections of the envelopes over their
height cells. A sufficiently fine finite partition and sufficiently small
positive gaps approximate the limiting volume `V`.

**Representatives under translation.** If the source lift is `(s,a)`, choose
the translated lift `(s−39/128,a−7/32)`. It differs by an integer vector
from the target point's canonical representative, and it lies in `[-1,1]^2`.
At a target `1/p` grid point, multiplying this chosen lift by `p` therefore
still gives an integer vector. Within the new fiber, translation cancels
from endpoint differences, preserving the source inequality exactly.
Other height cells may use different representatives: the mixed-cell part
of the lemma already pays their full possible squared distance. There is
no need to identify the source lifts with canonical target lifts.

## 5. Independent audit of the four-dimensional transfer constant

Suppose every sufficiently large prime has a four-dimensional finite block
of density at least `λ`, with compatible integer lifts and a potential
bounded by a constant `H` independent of the prime. Tensor `m` copies and
take a potential shell of width comparable to `t^−2`. The shell loses a
factor `O((mH+1)t²)`. Its AP endpoint differences lie in a box of relative
size at most `t^−4m`. For `N<t^(4m)`, the same slope-avoidance and translate
averaging argument as in `BlockCertificate.lean` gives

\[
r_3(N)+O(1)\ \ge\
\frac{c\,N\lambda^m}{(mH+1)t^2}
\]

for an absolute positive constant `c`. Choose `t` just above
`N^(1/(4m))`. Up to an additive `O(log(m+1))` in the exponent, the loss is

\[
m\log(1/\lambda)+\frac{\log N}{2m}.
\]

Optimizing `m` near `sqrt(log N/(2 log(1/λ)))` yields

\[
r_3(N)\ge
N\exp\!\left[-\left(\sqrt{2\log(1/\lambda)}+o(1)\right)
\sqrt{\log N}\right].
\]

Equivalently, every `C>sqrt(2 log(1/λ))` is valid eventually. For `λ=R²`
this coefficient is `2 sqrt(log(1/R))`, strictly smaller than the prior
`2 sqrt(log(1/ρ_*))`. The dimension-four factor is thus checked directly;
using the dimension-two expression `2 sqrt(log(1/λ))` would lose the gain.

This is a lower-bound improvement only. The independent upper bounds remain
far too large to give a matching theta estimate.

## 6. Audit of the explicit finite mesh and reproduction

The asymptotic-agent note gives the predetermined mesh `n=10^12`, retaining
intervals `(j/n+1/n²,(j+1)/n−1/n²)`. Its loss estimate `100/n` is safe:
all within-band angular endpoints have Lipschitz constant at most one, so
intersecting up to two angular intervals across a mesh cell loses at most
`4/n` in section length. Source height gaps lose at most `2/n`, and omitted
source endpoint cells cost at most `3/n`; source area loss is below `10/n`.
For two outer coordinates, `12/n` pays for discarded height strips, `8/n`
for old angular intersections, and `10/n` for the source approximation.
The combined `30/n` estimate already suffices.

The source angular potential is at most two, and its canonical angular
representatives lie in `[-1/2,1/2]`, so their squared distance is at most
one. Its height coefficient `2+12n^4` is sufficient: the different-cell
calculation only requires `2+10n^4`. The stated source potential bound
`4+12n^4` and outer coefficient `2+32n^4+48n^8` are valid conservative
choices, fixed before taking the prime-grid limit.

The `n=10^12` mesh above is aligned with the asymptotic-agent's `Δ=1/400`
patch. For the separate `δ=1/350` benchmark in this audit, either omit the
one additional boundary cell per coordinate (well inside the conservative
`100/n` bound) or choose a mesh divisible by 350. No alignment is assumed
without this adjustment.

Run `python literature/round3/verify_four_dimensional_benchmark.py` from the
research root. It checks the preliminary polygon areas with a separate
shoelace summation, checks disjointness, replays common-fiber clipping, and
checks the rational volume and radical comparisons. It writes
`four-dimensional-benchmark-certificate.json`. The geometry imports the
audited rational clipping helpers from the asymptotic-agent directory.
These arithmetic checks are distinct from the ordinary proof above;
neither is labeled as a kernel-checked theorem.

## 7. Audit of the larger finite portfolio

The later certificate `integrated-joint-fibers-40-4000.json` uses the same
source and translation, allowing a coordinate transpose in each height-cell
pair. It has 210 distinct positive unordered pairs on a grid of width
`1/4000`. I independently re-evaluated every selected pair from the endpoint
intersection `E_left∩E_right`, checked the exact chosen fiber area and
disjointness of its polygon pieces, checked the old affine-fiber integral,
and summed the contributions with multiplicity one on the diagonal and two
off the diagonal. All exact checks passed. The gain is

\[
\frac{53673915086494269}{1310720000000000000000000},
\]

and its ideal volume is

\[
\frac{340900036988378632842319766220941}
     {3686398805934080000000000000000000}
\approx0.09247508339022466.
\]

The same patching proof applies because each height cell has one fixed
fiber and potential. The transpose preserves the source potential
inequality with coordinates interchanged. For mirrored off-diagonal cells,
interchange the chosen orientation as well. Since `10^12` is divisible by
4000, these coarse boundaries align with the explicit fine mesh and incur
no additional omitted-cell loss. No claim that this portfolio is optimal
is needed or made.
