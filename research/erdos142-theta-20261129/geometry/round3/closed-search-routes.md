# Round-three negative routes and search limitations

These notes distinguish completed obstructions from numerical screens.

* **Adding a low-potential patch to the old signed block:** exact rational
  polygon coverage in `low_potential_holes.py` found that 2T-T fills the torus
  for the rational signed block tested. A patch requiring an open hole of
  2T-T cannot work there. This says nothing about other outer supports.
* **More one-dimensional angular components in the same envelope:** Deldor14's
  independent envelope-capacity theorem already proves the old section is
  optimal for the optimized fixed envelope. The successful joint-angular
  construction avoids this one-dimensional restriction.
* **Affine images of the old area-optimal source:** FFT screens of small
  unimodular matrices found no product-envelope improvement. These are finite
  numerical screens, not a theorem of impossibility.
* **Using only the old switching-order parameter regime:** the weighted search
  did not find an improvement. Allowing the full signed min-affine family was
  essential: the successful source (3/8,3/2,49/64) is outside that regime.
* **Height-doubling pullback:** it preserves the useful finite-gap source
  potential by paying all new mixed-sheet triples with a downward source
  carry. It preserves area, and the tested affine images did not give a new
  weighted gain. The exploratory screen is not a global obstruction.
* **Angular doubling pullback:** it is not generally a valid source. Existing
  antipodal angular fibers lift to quarter-spaced progressions with zero
  potential gap. This route was discarded.

FFT values occasionally overestimated exact polygon areas by several thousandths
at the coarse grids used. No FFT result is part of a positive proof. All actual
fiber gains were replayed using exact rational polygon intersections. The
floating translation optimizer is only a candidate generator; its candidates
were evaluated exactly before inclusion in any certificate.

The successful new method combines nonproduct angular supports with grouping
coordinates by their outer-height class. The algebraic parity amplification
is independent of any numerical optimizer.
