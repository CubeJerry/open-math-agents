# Four-dimensional shell transfer: reuse and remaining work

This is a source-level assessment of the checked round-2 transfer. It does not claim a checked four-dimensional certificate or a four-dimensional Roth lower-bound theorem.

## What already generalizes directly

Two lemmas in `ClaimGeometryPinned.lean` already have the required generality:

- `exists_potential_shell` applies to a finite subset of any type and a bounded real-valued potential.
- `roth_of_short_differences` applies to any finite abelian group, provided the short-difference set, invertible scalar actions, and finite cardinality inequalities are supplied.

A four-dimensional certificate can therefore use a block in

\[
(\mathbb Z/p\mathbb Z)^4
\cong \mathrm{Fin}\,2\to(\mathbb Z/p\mathbb Z\times\mathbb Z/p\mathbb Z)
\]

with four integer lifts, a bounded potential, and the sum-of-four-squares gap inequality. Its tensor power lives in

\[
G=\mathrm{Fin}\,m\to
  (\mathrm{Fin}\,2\to(\mathbb Z/p\mathbb Z\times\mathbb Z/p\mathbb Z)).
\]

Flattening `Fin m × Fin 2` to `Fin (2*m)` permits reuse of the existing `shortBox p (2*m) R` and `slopePerm p (2*m) d`. Alternatively, scalar permutations can act pointwise on the inner `Fin 2` function using `slopePerm p 2 d`; the generic finite-group transfer then requires no flattening.

For a certified block \(B_p\), the required cardinalities are

\[
|G|=p^{4m},\qquad |B_p^m|=|B_p|^m,
\qquad |D|\le(2R+1)^{4m}.
\]

The thin-shell proof uses the same argument as `BlockCertificate.shell_shortBox`: sum the certified gaps over the tensor factors, bound the total by twice the shell width, and bound each of the four coordinate differences by that total. Only the coordinate indexing and its finite sums change.

## What cannot be obtained by a type reshaping alone

`Certificate p` presently describes a block of **two** coordinates. `UniformDensity ρ H p₀` requires such a two-dimensional certificate for each sufficiently large prime. A nonproduct four-dimensional block does not furnish that hypothesis by reindexing or by replacing its density \(\lambda\) with \(\sqrt\lambda\).

The current asymptotic theorem also fixes the relationship between the tensor exponent and the ambient dimension. Its integer-parameter hypothesis is \(N<t^{2m}\). For four-coordinate tensor factors that condition becomes \(N<t^{4m}\), while the density numerator remains \(\lambda^m\).

Consequently the present asymptotic theorem is not directly callable for a four-dimensional block. A finite-certificate adapter and revised numerical parameter theorems are necessary.

## Expected numerical transfer

Assume a four-dimensional certificate family has density at least \(\lambda\), with potential bounded by a fixed \(H\), uniformly over sufficiently large primes. The same choices

\[
R=\lfloor p/(4t)\rfloor,\qquad
w=1/(128t^2),\qquad
L=128(mH+1)t^2
\]

give the expected integer-parameter inequality

\[
N\lambda^m
<128(mH+1)t^2\bigl(r_3(N)+2\bigr)
\quad\text{when }N<t^{4m}.
\]

Choose

\[
t=\left\lfloor\exp\!\left(\frac{\log N}{4m}\right)\right\rfloor+1.
\]

The exponential loss then becomes

\[
m\log(1/\lambda)+\frac{\log N}{2m}.
\]

Writing \(a=\log(1/\lambda)\), choose

\[
m=\left\lfloor\sqrt{\frac{\log N}{2a}}\right\rfloor+1.
\]

The leading coefficient is therefore

\[
\sqrt{2\log(1/\lambda)}.
\]

The existing floor estimates and polynomial-prefactor absorption can be adapted. Another implementation could flatten to an even number of coordinate pairs and redo only the rounding step with an even tensor parameter. Both approaches preserve the leading coefficient; neither is already an exported theorem in the current sources.

## Scope of the remaining formal work

No new asymptotic idea appears necessary, but the formal extension is substantive: a four-dimensional certificate structure; its tensor-shell lemma; the finite-parameter bridge; a revised integer and exponential estimate; and either a dimension-aware or even-parameter rounding/tail argument. A sensible implementation would extract the numerical optimization and final absorption as reusable lemmas instead of duplicating the entire old proof.

This work is separate from producing a finite four-dimensional certificate for the proposed region. In particular, the checked `HeightPatching.patch_from_cell_indices` and the arithmetic volume comparison do not supply the region's geometric hypotheses, finite-grid approximation, or integer-lift construction automatically.
