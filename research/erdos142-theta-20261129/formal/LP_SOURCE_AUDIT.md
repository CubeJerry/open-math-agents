# Independent audit of the finite joint angular source

**Result: no omitted geometric case or failed exact inequality was found in the frozen source certificate.**

The audited `lp-source-certificate.json` has SHA256

```
6a1776e14d1a7b4c47833a23bfa06bf2d2865fc8c798ec8de55f3b92dbeead50
```

The audit uses exact Python `Fraction` arithmetic and does not call the LP solver. Its report is `lp-source-independent-audit.json`; `audit_lp_source.py CERTIFICATE_JSON [REPORT_JSON]` reproduces the checks. This is an independent exact arithmetic and mathematical case audit, not a Lean replay of the finite source instance.

## Source data and interval conventions

There are 173 lower height intervals, 33 upper height intervals, and 239 angular rectangles after splitting the two upper angular branches. Lower heights lie strictly between 0 and 1/2. Upper heights are 1/2 plus the stored upper interval endpoints. All source heights are strictly positive and less than 1; their largest endpoint is

\[
5844249/10000000=0.5844249.
\]

The minimum gap between distinct height intervals is exactly

\[
\delta=1/5000000.
\]

All height and angular intervals should be interpreted as **open**. The inequalities on their endpoints are non-strict, so some forbidden equalities can occur only at removed boundaries. Removing these boundaries does not affect area.

## Positive height carries: complete case check

Write the modular height relation as \(2s_y=s_x+s_z+k\), with integer \(k\). Since all heights lie in \((0,1)\), positive carries other than \(k=1\) are impossible.

For \(k=1\):

- Two lower endpoints force the midpoint into the upper half. The exact possible incidence condition is intersection of the open intervals \(((a+c)/2,(b+d)/2)\) and the stored upper-offset interval \((u,v)\).
- One lower and one upper endpoint force the midpoint above 3/4. No source point has such a height.
- Two upper endpoints force the midpoint above 1, which is impossible.

The certificate's closed-overlap incidence test is conservative. On the frozen data there are exactly **1,617** incidences under both the closed and strict tests. For each of these, the independent validator checks both upper angular branches directly: the open interval of possible values of \(a_x+a_z-2a_y\) contains no integer. This gives **3,234 direct angular branch checks**, in addition to checking the signed linear constraints. The smallest lower/lower constraint slack is \(13/10000000000\).

Thus the omission of lower/upper constraints from the final finite certificate is justified by its actual support. No claim about a hypothetical extension to full upper support is needed.

## Local angular Jensen inequalities and gaps

The validator checks all signed cap hypotheses used by the already checked local angular lemmas:

\[
L,W\le1,\quad 0\le L+W\le1,
\]

and

\[
P,U,V,M\le1,\quad P+V\ge0,\quad M+U\ge0,
\]

together with

\[
P+U+2V\le2,\qquad P+U+2M\le2.
\]

In particular, the upper local argument includes the benign wrapped case between the two angular branches. It cannot be replaced by an assertion that every upper midpoint is an ordinary midpoint of a single angular interval.

Nonuniform cell lengths and missing height support do not introduce a new case. When the endpoint heights lie in the same open interval and the height carry is zero, their midpoint lies in that interval. Since distinct intervals are disjoint, any midpoint belonging to the source has the same height-cell index. Endpoints in distinct intervals are separated by at least \(\delta\).

Consequently the existing finite-layer potential argument applies with

\[
F(s,a)=M s^2+4u^2,
\qquad M=150000000000002=2+6/\delta^2,
\]

where \(u=a\) in a lower cell or the negative upper branch, and \(u=a-1/2\) in the positive upper branch. Its height bound is \(M+1\). Negative height carries and different-cell zero-carry triples are paid for by the height quadratic; same-cell zero-carry triples use the local angular inequality.

## Translation, restriction, and area

The height translation is exactly \(\tau=122951/400000=p/4\), and the second-coordinate translation is zero. Subtracting a fixed translation preserves modular three-term progression relations and ordinary endpoint differences. The target source coordinates are \((s-\tau,a)\).

Every translated rectangle in the frozen data lies inside the canonical square \([-1/2,1/2]^2\), with open interiors. The validator reconstructs all 239 rectangles from the interval/profile data and confirms that their interiors are pairwise disjoint. The two intervals making up each outer envelope are also disjoint. Therefore summing products of clipped interval lengths does not double count area.

The independently recomputed clipped area is exactly

\[
\frac{246008446102725931}{1200000000000000000}
=0.20500703841893828\ldots.
\]

Further intersection with any common outer-envelope rectangle only removes source points, so the same source potential and its bound remain valid. For finite-grid use, evaluate the continuous source potential after translation while assigning integer lifts in the **target** coordinates. There is no need to assert that translation maps the original source p-grid to itself; that assertion would generally be false for a fixed rational translation and arbitrary primes.

## Boundaries of this audit

This audit checks the finite joint angular source and its pointwise clipped area. It does not establish the outer envelopes' positive-carry exclusion, an integrated outer-cell volume, the many-coordinate pairing argument, or the higher-dimensional shell-to-Roth transfer. Those are separate parts of the construction.
