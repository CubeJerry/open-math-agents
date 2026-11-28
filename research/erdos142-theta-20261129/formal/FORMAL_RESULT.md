# Signed profile: checked density 0.30409 and a general patching theorem

## Verification boundary

The complete two-dimensional signed-profile lower-bound chain passes Lean 4.33.1 with `-j1 -DwarningAsError=true`. All audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. This is a lower bound for the exact extremal function used in Erdős 142. It is not a matching upper bound, a Theta formula, or a ratio-one asymptotic.

The separate `HeightPatching.lean` module proves a conditional, dimension-independent gluing theorem for height cells and bounded angular potentials. It does not instantiate or certify the new four-dimensional region being studied in parallel. The two verification claims must remain separate.

## Exact lower-bound endpoint

`Erdos142SignedLowerBound.r_three_eventual_of_constant` proves that, for every real number

\[
C>2\sqrt{\log(100000/30409)},
\]

there is an integer \(N_0\) such that every \(N\ge N_0\) satisfies

\[
N\exp\!\left(-C\sqrt{\log N}\right)
\le \operatorname{maxCard}(3,N).
\]

Here `maxCard` is `Set.IsAPOfLengthFree.maxCard 3 N`, definitionally the `Erdos142.r 3 N` used by the upstream problem. The open problem module is not imported. `RothBridge.lean`, already checked in round 2, supplies the transfer from Mathlib's `rothNumberNat`.

The leading threshold is approximately **2.1821380055**, compared with approximately 2.1945138909 for the previously checked density 3/10. The new `r_three_eventual_epsilon` theorem states the corresponding epsilon form. `leading_constant_lt_three_tenths` proves the strict comparison without using decimal approximations.

This formalizes a stronger already identified rational profile. It does not assert that the ordinary profile or its area was first discovered in this checkpoint.

## Compact signed-profile certificate

The rational parameters are

\[
p=69/56,\qquad q=25/28,\qquad w=3/28.
\]

For every positive integer refinement scale \(t\), the height mesh has denominator \(476t\), with \(238t\) lower cells and \(200t\) upper cells. The common width denominator is \(26656t\). The six signed integer numerators are

\[
\begin{aligned}
L_i&=69i,\\
W_i&=\min(2856t+50i,\;26656t-69(i+1)),\\
U_j&=26656t-138(j+1),\\
P_j&=\min(U_j,\;2856t+100j),\\
V_j&=\min(11900t+19j,\;20944t-100(j+1)),\\
M_j&=\min(V_j,\;6188t+138j).
\end{aligned}
\]

`SignedRationalProfile.widths_valid` proves the signed geometry constraints symbolically for every positive \(t\). Individual upper radii may be negative; the actual interval widths \(P_j+V_j\) and \(M_j+U_j\) remain nonnegative. The signed geometry interface also permits lower off-center intervals under their cap and total-width constraints.

The piecewise breakpoints are exactly \(200t,100t,76t,48t\). Affine-sum identities prove the total number of angular microcolumns:

\[
S(t)=15433824t^2-71444t.
\]

The proof does not enumerate the cells. The corresponding untrimmed area tends to \(579/1904\). The current asymptotic endpoint uses one fixed finite refinement and certifies density 30409/100000; it does not claim a Lean theorem for every density below the limiting area.

For the checked instance, \(t=1000\) and

\[
S(1000)=15433752556000.
\]

Each height cell is divided into 1,000,000 microcells, with one microcell removed at each end. The finite index type therefore has exactly

\[
999998\cdot15433752556000
\]

members. Sigma-type cardinality is proved before substituting the large mesh size, so the kernel never has to enumerate this family.

| Parameter | Exact value |
| --- | ---: |
| Height grid denominator | 476000000000 |
| Angular grid denominator | 106624000 |
| Height separation | 1/238000000000 |
| Potential coefficient \(M\) | 339864000000000000000002 |
| Potential height bound \(H=M+1\) | 339864000000000000000003 |
| Prime threshold \(p_0\) | 476000000000000000 |
| Certified density | 30409/100000 |

The retained microcell area is approximately 0.3040946228. Including the two finite-grid losses, the guaranteed density is approximately 0.3040940146, strictly above 0.30409. The formal proof checks the corresponding rational inequality exactly.

`SignedRational.LargeMesh.density_30409` proves `UniformDensity (30409/100000) H p₀`. The very large fixed potential and prime threshold affect the eventual threshold \(N_0\), not the leading square-root-log coefficient in the already checked asymptotic bridge.

## General height-cell patching

`Erdos142HeightPatching.patch_from_cell_indices` works in any finite number of height coordinates. Write

\[
Q=\sum_i(x_i^2+z_i^2-2y_i^2),
\qquad
D_s=\sum_i(x_i-z_i)^2.
\]

Assume positive height coordinates and integer carries \(m_i\le0\) satisfying \(2y_i=x_i+z_i+m_i\). The module proves \(D_s\le2Q\). A nonzero carry gives \(2Q\ge1\); a height-coordinate separation at least \(\delta\) gives \(2Q\ge\delta^2\).

The cell interface assumes that equal endpoint cell indices and zero carries force the midpoint into the same cell, and that unequal endpoint cell indices supply a coordinate separated by \(\delta\). Local angular Jensen inequalities handle the same-cell, zero-carry case. For every other case, bounded local angular potentials and

\[
\frac{(M-2)\delta^2}{2}\ge2H+A
\]

give

\[
D_s+D_a\le MQ+\psi_x+\psi_z-2\psi_y,
\]

provided \(D_a\le A\), \(\psi_x,\psi_z\ge0\), and \(\psi_y\le H\).

The quantity \(D_a\) may be squared distance between globally assigned **real lifts**. It is not required to be torus distance. For real angular lifts in \([-1,1]^d\), one may supply \(A=4d\). `patchedPotential_gap_identity` expresses the right side as the gap of \(F(s,a)=M\sum_i s_i^2+\psi(a)\); `patchedPotential_bounds` gives \(0\le F\le Md+H\) when the heights lie in \([0,1]^d\) and \(0\le\psi\le H\).

Instantiating these hypotheses for a particular four-dimensional region, proving its exact volume, and transferring its finite certificate through a suitable higher-dimensional shell argument are separate obligations.

## Replay inputs

`dependency-order.json` lists the complete local dependency closure, including the frozen round-2 sources. `endpoint-verification.json` records the 13 new source hashes and their successful local compilation logs. The standalone source directory contains that closure and the pinned upstream `FormalConjecturesForMathlib.Combinatorics.AP.Basic` source.

The runtime pins are Lean **4.33.1**, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Compilation uses the direct pinned Lean executable and an explicit `LEAN_PATH` containing the local source/output directory and the cached package library directories. No Lake configuration or tracked upstream source was changed.

The parent coordinator performs the fresh isolated replay before publishing the checkpoint. The logs supplied here are successful per-module local replays, not a claim that this final source bundle has already had that independent replay.
