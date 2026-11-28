# Pairing rare height classes amplifies joint fibers

## Result and scope

The common joint fiber in `joint-fiber-construction.md` yields a fixed torus
block in dimension 40,000 with a bounded quantitative midpoint potential and
volume greater than (0.3041)^20000. Here 0.3041 is an effective two-dimensional
density base, not the volume of a two-dimensional block. It exceeds
rho*=(17-6sqrt(2))/28. The transferred lower-bound coefficient improves to
2sqrt(log(1/0.3041))=2.1821078656..., from 2.1821166248.... This is not a Theta
formula. No complete Lean proof is asserted.

## One class

Let old angular sections have lengths c(s) and total area A. Their enlarged
envelope has no upward height carries. Suppose a height interval I of length
Delta has a common two-dimensional angular fiber K of area J and bounded
quantitative midpoint potential, contained in every E_s times E_t, s,t in I.
Choose also a common one-dimensional section C of length 0<c_I<=sqrt(J).

In dimension 2d, list the indices whose outer heights lie in I, in increasing
order. Pair consecutive indices and place K on every angular pair. If one
index remains, put C there. Other indices use old angular sections.

The pairing is constant on each vector of finite outer height-cell labels.
Equal endpoint labels and zero carries put the midpoint in the same vector,
so one common product angular potential applies. Differing labels or negative
carries supply height curvature that pays bounded mismatch. Upward carries
are excluded coordinatewise by the enlarged envelope. Thus the finite-cell
gluing proof works in every fixed finite d.

Put x=A-integral_I c, y=Delta sqrt(J), r=c_I/sqrt(J). Exact integration gives

$$
V_d=\sum_{m=0}^d\binom dm x^{d-m}y^m r^{m\bmod2}
=\frac{1+r}{2}(x+y)^d+\frac{1-r}{2}(x-y)^d.
$$

For x>=y and 0<r<=1 this is at least (1+r)(x+y)^d/2. Hence every base below
B=x+y=A+Delta(sqrt(J)-cbar) is attained in some fixed finite dimension.
The prefactor is independent of d. The gain is linear in the frequency of I;
pairing coordinates in advance would make it quadratic.

## Exact one-class example

Use outer parameters 122951/100000,89181/100000,10819/100000; source parameters
3/8,3/2,49/64; translation (39/128,7/32); I=(1/2,1/2+1/400). The certified values are

$$
A=\frac{206427919027}{678822400000},\quad
J=\frac{120829218185171}{600000000000000},\quad
\bar c=\frac{35725133}{80000000},\quad\Delta=\frac1{400}.
$$

Thus B=0.3041025735958191248.... The common intersection of the original upper
sections over I has length c_I=c_0-p Delta/2, where c_0=356721/800000 and
p=122951/100000. It satisfies c_I>2/5 and c_I^2<J<1/4, hence 4/5<r<1.

An exact comparison is

$$
J-\left(\bar c+\frac{0.304102-A}{\Delta}\right)^2
=\frac{2223406648965240555209}{10799996501760000000000000}>0.
$$

The verifier also checks B>0.304102001 by rational squaring.

## Finite version and explicit dimension

Fix n=10^12. Use height intervals (j/n+1/n^2,(j+1)/n-1/n^2), first for the
source, then the outer axes, omitting boundary-crossing cells. Coarse endpoints
of I align with the fine mesh. Write J_n for the finite inner joint area,
Delta_n for retained length inside I, x_n for old finite area outside I. The
Lipschitz endpoint estimates imply

$$
J_n\ge J-10/n,\qquad\Delta_n\ge\Delta-2/n,\qquad x_n\ge x-10/n.
$$

Since J_n>1/5, conservatively B_n=x_n+Delta_n sqrt(J_n)>B-100/n>0.304102.
Also J-c_I^2>10/n, so 4/5<r_n=c_I/sqrt(J_n)<=1. The actual finite volume
exceeds (9/10)B_n^d. For d=20000 and beta=0.3041, Bernoulli gives

$$
\frac9{10}\left(\frac{0.304102}{\beta}\right)^d
\ge\frac9{10}\left(1+d\frac{0.304102-\beta}{\beta}\right)
=\frac{30969}{30410}>1.
$$

Thus the finite 40,000-dimensional block has volume greater than beta^20000.

An explicit source-potential bound is H=4+12n^4. The full angular potential
lies in [0,dH]. With delta=1/n^2, use

$$
F(s,a)=C\sum_i s_i^2+g_{\text{cell labels}}(a),\qquad
C=2+\frac{4dH+8d}{\delta^2}.
$$

A differing height label supplies curvature delta^2/2; a negative carry at
least 1/2. Reserve coefficient two for height distance; the remainder pays
mismatch at most 2dH and angular squared distance at most 4d for real lifts
in [-1,1]^d. Equal labels and zero carries use the angular potential directly.

## Several classes and an even-count simplification

For disjoint intervals I_i, let common pair fibers have areas J_i and common
positive leftover lengths c_i. Pair separately within each class. Set
x=A-sum_i integral_{I_i}c, y_i=|I_i|sqrt(J_i), and r_i=min(1,c_i/sqrt(J_i)).
The multinomial theorem and a uniform lower bound on all parity factors give

$$
V_d\ge\left(\prod_i r_i\right)
\left(A+\sum_i|I_i|(\sqrt{J_i}-\bar c_i)\right)^d.
$$

The prefactor is independent of d. Rational q_i<sqrt(J_i) give a rational
lower effective base A+sum_i |I_i|(q_i-cbar_i).

The literature reviewer supplied an even simpler variant. Omit height vectors
with an odd count in any selected class, requiring no leftover sections. If d
is even and there are m classes, the exact volume is

$$
2^{-m}\sum_{\sigma\in\{\pm1\}^m}
\left(x+\sum_i\sigma_i y_i\right)^d
\ge 2^{-m}\left(x+\sum_i y_i\right)^d.
$$

Every summand is nonnegative because d is even. The same effective base follows
from pair fibers alone. This simplification is useful for rational certificates
involving many classes.

The diagonal entries in `translated-joint-fibers-40-4000.json` give the base
0.304108109247595... before finite approximation. The parent agent is certifying
stronger finite source fibers independently. The clean one-class theorem above
does not depend on those stronger calculations.

Control a per-coordinate base before exponentiating; an absolute volume-error
estimate afterward is insufficient. Fix the desired effective base, choose
finite inner approximations preserving a strict margin, choose a sufficiently
large fixed dimension, and only then apply the transfer as interval size tends
to infinity. Equivalently, one can fix the dimension first and then choose
arbitrarily fine finite approximations using its strict margin.

Run `python certify_pairing_amplification.py` for exact scalar checks. The area
J is independently certified by `certify_four_dimensional_gain.py`.

## Stronger independently replayed 17-class certificate

The parent agent constructed a finite source of 239 disjoint rational
rectangles and audited its signed interval constraints. Its exact source hash is
`6a1776e14d1a7b4c47833a23bfa06bf2d2865fc8c798ec8de55f3b92dbeead50`.
Using this source on 17 intervals of width 1/4000 gives rational lower square
roots q_i and the exact lower effective base

$$
B_{\rm rat}=\frac{258047180709107019}{848528000000000000}
=0.3041115681616953\ldots.
$$

The gain over the outer area is 231590243/16000000000000. Independent replay
checked the source rectangles' disjointness, all 17 translated intersection
areas, every q_i^2<J_i, all old-section integrals and the exact gain sum.
The compact results are in `root-amplification-independent-audit.json`.
Source potential validity is supplied by the separate parent/formal audits;
the rectangle-area replay alone does not establish it.

The rational target rho=6082231/20000000=0.30411155 is below B_rat by
15410707019/848528000000000000. Since the source is already finite, only the
outer height mesh requires approximation. For n=10^12, the outside old area
loses at most 10/n and the selected class lengths lose at most 2/n in the
per-coordinate base. Thus the actual finite base exceeds rho+10^-8.

An explicit, deliberately large dimension can be supplied without evaluating
huge powers. Put q=30411156 (even) and d=17q=516989652. Bernoulli gives
(1+10^-8/rho)^q>2. The even-count construction has volume at least
2^-17 times the finite base to the power d, and hence exceeds rho^d. Its
total dimension is 1033979304. Existence of some fixed dimension is all the
asymptotic transfer needs; this dimension bound is not optimized.

The resulting leading-coefficient threshold is
2sqrt(log(1/rho))=2.182073054774.... More generally every effective base
strictly below B_rat can be attained in a sufficiently large fixed dimension.

## Generalization to angular groups of arbitrary size

The mechanism is not restricted to pairs. On a height class I_i of length
ell_i, suppose a common m_i-dimensional angular support has volume v_i and a
bounded quantitative potential. Group its coordinate indices in packets of
m_i, and omit height vectors whose count in that class is not divisible by
m_i. Put y_i=ell_i v_i^(1/m_i). Let x>0 be the integrated contribution of the
unrestricted old outside class. The effective base is then

$$
B=x+\sum_i y_i.
$$

To see this, let M=product_i m_i and zeta_i=exp(2 pi i/m_i). Root-of-unity
filtering expresses the exact volume as

$$
Z_d=\frac1M\sum_{0\le r_i<m_i}
\left(x+\sum_i y_i\zeta_i^{r_i}\right)^d.
$$

The all-zero term equals B^d. Every other term has modulus strictly less than
B^d, because x and all y_i are positive and at least one phase differs from
one. With finitely many phases, their moduli are at most kappa^d B^d for one
kappa<1. Hence Z_d>=B^d/(2M) for every sufficiently large d. The finite-cell
potential proof is unchanged. Every effective density below B therefore occurs
in some fixed dimension.

This proves a local-to-global grouping principle for any already certified
finite angular supports. It does not assert that optimal supports, their
capacities, or an extremal function are known. The explicit construction above
uses only m_i=2, for which the even-d parity proof is elementary and sharper.
