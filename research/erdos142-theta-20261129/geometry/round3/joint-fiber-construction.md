# A nonproduct four-dimensional torus block

This is the transparent four-dimensional checkpoint. The subsequent
`pairing-amplification.md` uses the same fiber in higher dimensions and gives
stronger effective density bases, including an independently checked finite
source benchmark above 0.30411155.

## Result and status

There is a bounded quantitative midpoint potential on a finite union of rational boxes in the four-dimensional torus whose measure is strictly greater than

$$
\boxed{\lambda=\frac{1849501}{20000000}=0.09247505.}
$$

This exceeds the square of the previous two-dimensional limiting density

$$
\rho_* = \frac{17-6\sqrt2}{28}:
\qquad \lambda>\rho_*^2.
$$

The numerical improvement in the density base is small. The new mechanism is a joint two-dimensional angular fiber that beats the product of two individually optimal one-dimensional fibers. This does not solve the Theta variant of Erdős 142. The argument is ordinary mathematics with exact rational polygon checks; no complete Lean formalization is claimed.

## 1. Profiles and an enlarged outer envelope

For parameters p,q,w, write R=p+q and h=(1-w)/R. Define

$$
\begin{aligned}
L(s)&=ps,&W(s)&=\min(w+qs,1-ps),\quad 0<s<1/2,\\
U(t)&=1-2pt,&P_0(t)&=2w+q-1+2qt,&P(t)&=\min(U(t),P_0(t)),\\
V_1(t)&=1-2w-2qt,&V_0(t)&=1-w-q/2+(p-q)t,\\
V(t)&=\min(V_1(t),V_0(t)),&M_0(t)&=p-1+2pt,&M(t)&=\min(V(t),M_0(t)),
\end{aligned}
$$

where 0<t<h. The lower angular section at height s is

$$
A_s=(-L(s)/2,W(s)/2),
$$

and the original upper section at height 1/2+t is

$$
B_t=((1-V(t))/4,(1+P(t))/4)
\cup((-1-M(t))/4,(-1+U(t))/4).
$$

The enlarged upper envelope is

$$
E_t=((1-V_1(t))/4,(1+P(t))/4)
\cup((-1-M_e(t))/4,(-1+U(t))/4),\quad
M_e(t)=\min(V_1(t),M_0(t)).
$$

The global envelope formed by A_s and E_t has **no upward height carries**: every modular progression in it satisfies 2s_y≤s_x+s_z. This statement does not assume that E_t itself has an angular potential.

For lower endpoint heights a,c and upper midpoint offset t=(a+c)/2, the exclusions are

$$
L(a)+L(c)+U(t)=1,\qquad W(a)+W(c)+V_1(t)\le1.
$$

Replacing U by P≤U or V_1 by M_e≤V_1 gives the other two interval-separation inequalities. For a lower/upper pair and upward target offset t=1/4+(a+c)/2,

$$
P(c)+2W(a)+2V_1(t)\le1,\qquad
M_e(c)+2L(a)+2U(t)\le1.
$$

Use P≤P_0, W(a)≤w+qa for the first, and M_e≤M_0, L(a)=pa for the second. Their affine upper bounds equal one. The versions with M_e(t) or P(t) are weaker. These separate angular sums from doubled target intervals and their integer translates. Upper/upper endpoints cannot have an upward-height midpoint. Thus any selected subset of this envelope inherits the no-upward property.

For the outer construction take

$$
p_o=\frac{122951}{100000},\quad q_o=\frac{89181}{100000},\quad
w_o=\frac{10819}{100000}.
$$

The ideal signed block has exact area

$$
\alpha_o=\frac{206427919027}{678822400000}
=0.30409709377150784\ldots.
$$

## 2. A different valid two-dimensional source

Use a source block T_s from the same minimum-of-affine profiles at

$$
p_s=3/8,\quad q_s=3/2,\quad w_s=49/64,\quad h_s=1/8.
$$

This is outside the former switching-order regime. Its profiles simplify to

$$
\begin{aligned}
L(s)&=3s/8,&W(s)&=\min(49/64+3s/2,1-3s/8),\\
P(t)&=U(t)=1-3t/4,\qquad
V(t)=-17/32-3t,\\
M(t)&=\min(-17/32-3t,-5/8+3t/4).
\end{aligned}
$$

The lower breakpoint is 1/8 and the only nontrivial upper breakpoint is 1/40. Direct integration gives

$$
|T_s|=329/1280.
$$

Validity does not depend on the old parameter-order assumptions:

* All offsets are in [-1,1]. The lower interval has nonnegative length at most 1/2.
* P+V=(15/4)(1/8-t)≥0. For t≤1/40, U+M=3/8; afterwards U+M=P+V≥0.
* M≤V, and both upper angular inequalities follow from P+U+2V=15/16-(15/2)t≤2.
* For a lower/lower pair with t=(a+c)/2, L(a)+L(c)+U(t)=1 and W(a)+W(c)+V(t)≤1. The versions with P=U and M≤V follow.
* A lower/upper upward midpoint has height at least 3/4, outside this source, whose height is at most 5/8. Upper/upper upward midpoints are also absent.

Here is the slice-potential argument explicitly. For an upper slice, put e=1 on the positive arc and e=0 on the negative arc, and fold u=a-e/2 into (-1/2,0). For a modular midpoint triple, δ=u_x+u_z-2u_y belongs to {0,±1/2}. Equal endpoint labels force δ=0; distinct endpoint labels force δ=±1/2. The inequalities P+U+2V≤2 and P+U+2M≤2 give δ<1/2, for either midpoint label, so the positive carry is excluded. If δ=0, the squared gap of the potential 8u² is 4(u_x-u_z)², at least (a_x-a_z)² because the endpoint labels agree. If δ=-1/2, direct expansion gives

$$
u_x^2+u_z^2-2u_y^2
=\frac{(u_x-u_z)^2}{2}-u_y+\frac18\ge\frac18.
$$

The potential gap is therefore at least one, which bounds (a_x-a_z)² for a_x,a_z∈(-1/2,1/2). On a lower interval of length at most 1/2 there is no angular carry, and 8a² supplies the same endpoint-distance bound. Both slice potentials lie in [0,2]. Taking constant inner slices on finitely many separated height intervals therefore gives bounded strong Jensen potentials and areas tending to 329/1280. We do not assert one bounded potential for the untrimmed ideal profile.

Translate by

$$
\tau=(39/128,7/32),\qquad \widetilde T_s=T_s-\tau.
$$

Its real representatives lie in (-1/2,1/2)². No torus wrap is needed for the intersections used below. Translation preserves the progression relation and squared endpoint distances.

## 3. Exact joint-fiber gain and its integral

As a preliminary comparison, at outer parameters 69/56,25/28,3/28 and upper offset zero, the one-dimensional optimum is 25/56. Exact clipping gives

$$
|\widetilde T_s\cap(E_0\times E_0)|
=\frac{2623233}{12845056}
>\left(\frac{25}{56}\right)^2,
$$

with difference 63233/12845056≈0.004922750044842155. The sharp one-dimensional capacity bound does not prohibit this joint two-dimensional improvement.

For the integrated construction use the outer rational parameters in Section 1 and put Δ=1/400. On 0<t<Δ, the positive envelope arc translates right at speed q_o/2 and the negative arc translates left at speed p_o/2. Their common inner envelope is

$$
E^-=
\left(\frac{w_o}{2}+\frac{q_o\Delta}{2},\frac{w_o}{2}+\frac{q_o}{4}\right)
\cup\left(-\frac{p_o}{4},-\frac{p_o\Delta}{2}\right)
$$

or explicitly

$$
\left(\frac{4416781}{80000000},\frac{110819}{400000}\right)
\cup\left(-\frac{122951}{400000},-\frac{122951}{80000000}\right).
$$

Set K=Ṫ_s∩(E^-×E^-). Exact polygon arithmetic gives

$$
J=|K|=\frac{120829218185171}{600000000000000}
=0.20138203030861834\ldots.
$$

The original angular section length on this short interval is

$$
c(t)=c_0+R_ot/4,\qquad c_0=\frac{356721}{800000},
\qquad \bar c=c_0+R_o\Delta/8=\frac{35725133}{80000000}.
$$

Start from the product of two ideal outer blocks. On the upper-height rectangle (s_1,s_2)∈(1/2,1/2+Δ)², replace the product angular section by the single fixed fiber K. The resulting ideal volume is

$$
\mathcal V=\alpha_o^2+\Delta^2(J-\bar c^2),
$$

where

$$
\Delta^2(J-\bar c^2)=
\frac{7535919664481}{614400000000000000000}
\approx1.2265494245574545\times10^{-8}
$$

and

$$
\mathcal V=
\frac{159796842771583448480231907809}{1727999440281600000000000000000}
\approx0.09247505470577147.
$$

In particular 𝒱-λ>4/10⁹. To compare λ to the old product density exactly, use

$$
\rho_*^2=\frac{361-204\sqrt2}{784},\qquad
\frac{361-784\lambda}{204}=\frac{21213203}{15000000}>0,
$$

and

$$
2-\left(\frac{21213203}{15000000}\right)^2
=\frac{18480791}{225000000000000}>0.
$$

Thus λ>ρ_*² without floating-point comparison.

## 4. Cross-height compatibility

The ideal fiber description is an area calculation. Realize it using finitely many open height intervals with positive gaps. Their closures stay inside a lower or upper band and do not cross the patch endpoint 1/2+Δ. Let δ>0 be a common lower bound for the separation between distinct retained intervals.

On a pair of height intervals inside the patch rectangle, use one fixed finite inner approximation of the translated source, intersected with E^-×E^-. Its common angular potential is the translated source potential. On any other pair use the product of constant inner angular sections of the original outer profiles, with the sum of their one-dimensional potentials.

Every projection (s_i,a_i) remains in the enlarged envelope, so **each outer height coordinate separately has no upward carry**. This is the only property supplied by the envelope. Angular Jensen inequalities come from the actual source or the actual one-dimensional section potentials.

Normalize the finitely many angular potentials to lie in [0,H] for a common finite H. Retain real angular representatives, not only circular distances. Here they are in [-1/2,1/2]; the conservative bound below even permits [-1,1]. Define on a cell pair

$$
F(s_1,s_2,a_1,a_2)=C(s_1^2+s_2^2)+g_{ij}(a_1,a_2),
\qquad
C=2+\frac{4H+16}{\delta^2},\quad0<\delta\le1.
$$

For any modular progression there are three exhaustive cases.

1. **A negative outer carry occurs.** In that coordinate the squared-height Jensen gap is at least 1/2. The other coordinate's gap is nonnegative. After reserving coefficient two to pay the squared height difference, the remaining contribution is at least 2H+8. It pays the worst angular-potential mismatch, at least -2H, and the angular endpoint distance, whose square is at most eight for representatives in [-1,1]².
2. **Both carries are zero but the endpoints have different height intervals in some coordinate.** Their height difference there is at least δ. The squared-height Jensen gap is at least δ²/2. The same estimate pays all angular terms.
3. **Both carries are zero and the endpoint interval labels agree in both coordinates.** The midpoint heights lie in those same intervals. All three points therefore use the same angular support and the same angular potential, whether it is the new joint fiber or an old product fiber. That angular Jensen inequality applies, and C≥2 supplies the height part.

The elementary height identities used here are

$$
s_x^2+s_z^2-2s_y^2\ge\tfrac12(s_x-s_z)^2
$$

under nonnegative heights and no upward carry, and a gap of at least 1/2 when 2s_y=s_x+s_z-k for an integer k≥1. The latter follows by writing u=(s_x+s_z)/2≥k/2 and expanding 2u²-2(u-k/2)²≥k²/2.

Hence F(x)+F(z)-2F(y)≥||x-z||² for actual real representatives in every case. Different cell potentials need no compatibility: height curvature handles precisely the cases where they differ.

## 5. An explicit finite approximation

The ideal description can be made completely finite with a predetermined rational mesh. Take n=10¹² and retain height intervals

$$
I_j=(j/n+1/n^2,(j+1)/n-1/n^2).
$$

Omit mesh cells crossing a band endpoint or patch endpoint. On each retained interval take the intersection of its angular sections over the whole interval. First do this for the source, then for the two outer height coordinates. All interval endpoints and potentials are rationally specified. The resulting set is a finite union of rational boxes, although the number of boxes is large.

Each angular endpoint in both profiles used here is Lipschitz with constant at most one within a height band. There are at most two angular intervals per height. Thus angular intersection over a mesh interval loses at most 4/n in section length. All inserted gaps lose at most 2/n in height measure. Omitted endpoint cells cost only a fixed additional multiple of 1/n.

A source area loss bound 10/n is sufficient. For the outer construction, counting both height coordinates, omitted endpoint cells, old angular intersections, and the source loss gives total volume loss at most 100/n. More explicitly, at most 12/n pays the discarded outer height strips, 8/n pays the old angular intersections, and 10/n pays the source approximation; 100/n is a conservative bound. At the specified n it is 10⁻¹⁰, less than the exact margin 4×10⁻⁹ above λ.

For explicit potential bounds, a source height coefficient 2+12n⁴ suffices. Its potential is then in [0,4+12n⁴]. The two old angular potentials sum to at most four, so use H=4+12n⁴ and δ=1/n² in Section 4. An explicit outer coefficient is

$$
C=2+(4H+16)n^4=2+32n^4+48n^8.
$$

The constants are huge but finite; this is an existence construction of one fixed positive-density block. Its density is greater than λ and its potential is a bounded, rationally specified piecewise quadratic function. No enumeration of the unknown extremal function is involved.

## 6. Consequence and limitations

The standard dimension-four torus-block transfer uses the density through

$$
C_4=\sqrt{2\log(1/\lambda)}.
$$

Because λ>ρ_*², this coefficient is strictly smaller than the previous 2sqrt(log(1/ρ_*)). Applying that transfer is separate from the polygon computation. This changes a lower-bound constant, not a matching upper bound or an explicit Theta formula.

The local fiber improvement is about 2.47% at the preliminary rational height-zero example. The certificate in this note deliberately uses one common source on a tiny height rectangle, so the global improvement is much smaller. More cell pairs may use different sources: the cross-height proof already permits this.

## Reproduction and independent checks

Run `python certify_four_dimensional_gain.py` in this directory. All polygon areas and comparisons use rational arithmetic. It writes `four-dimensional-gain-certificate.json`. Supporting files are `general_signed_family.py`, `exact_product_fiber.py`, and the preceding round's `polygon_extension.py`.

The literature agent independently checked signed feasibility, the cross-box potential argument, the periodic polygon counts and disjointness, and a nearby rational integrated example. The search scripts and FFT screens are not used in the proof. No numerical search establishes a global optimum.
