import LayerGeometryCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Dimension-independent gluing of bounded angular potentials over separated
height cells. The angular quantity may be squared distance between globally
assigned real lifts; the bound A is deliberately independent of torus distance.
-/

namespace Erdos142HeightPatching
noncomputable section

private theorem scalar_curvature {x y z : ℝ} {m : ℤ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hm : m≤0)
    (he : 2*y=x+z+(m:ℝ)) :
    (x-z)^2≤2*(x^2+z^2-2*y^2) := by
  have hmR : (m:ℝ)≤0 := by exact_mod_cast hm
  nlinarith only [mul_nonneg
    (show 0≤(x+z)/2-y by linarith only [he,hmR])
    (show 0≤(x+z)/2+y by linarith only [hx,hy,hz])]

private theorem scalar_negative_carry {x y z : ℝ} {m : ℤ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hm : m≤0) (hm0 : m≠0)
    (he : 2*y=x+z+(m:ℝ)) :
    1≤2*(x^2+z^2-2*y^2) := by
  have hmR : (m:ℝ)≤-1 := by exact_mod_cast (show m≤-1 by omega)
  nlinarith only [mul_nonneg
    (show 0≤(x+z)/2-y-1/2 by linarith only [he,hmR])
    (show 0≤(x+z)/2+y+1/2 by linarith only [hx,hy,hz]),
    sq_nonneg (x-z),hy]

variable {ι κ : Type*} [Fintype ι]

def heightGap (x y z : ι → ℝ) : ℝ := ∑ i, ((x i)^2+(z i)^2-2*(y i)^2)
def heightDistance (x z : ι → ℝ) : ℝ := ∑ i, (x i-z i)^2

theorem height_curvature {x y z : ι → ℝ} {m : ι → ℤ}
    (hx : ∀i,0<x i) (hy : ∀i,0<y i) (hz : ∀i,0<z i)
    (hm : ∀i,m i≤0) (he : ∀i,2*y i=x i+z i+(m i:ℝ)) :
    heightDistance x z≤2*heightGap x y z := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => scalar_curvature (hx i) (hy i) (hz i) (hm i) (he i))
  simpa only [heightDistance,heightGap,Finset.mul_sum] using h

theorem height_gap_nonnegative {x y z : ι → ℝ} {m : ι → ℤ}
    (hx : ∀i,0<x i) (hy : ∀i,0<y i) (hz : ∀i,0<z i)
    (hm : ∀i,m i≤0) (he : ∀i,2*y i=x i+z i+(m i:ℝ)) :
    0≤heightGap x y z := by
  have hd : 0≤heightDistance x z := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hc := height_curvature hx hy hz hm he
  linarith

theorem height_gap_of_negative_carry {x y z : ι → ℝ} {m : ι → ℤ}
    (hx : ∀i,0<x i) (hy : ∀i,0<y i) (hz : ∀i,0<z i)
    (hm : ∀i,m i≤0) (he : ∀i,2*y i=x i+z i+(m i:ℝ))
    (hn : ∃i,m i≠0) : 1≤2*heightGap x y z := by
  classical
  obtain ⟨i,hi⟩ := hn
  have hp := scalar_negative_carry (hx i) (hy i) (hz i) (hm i) hi (he i)
  have hq : ∀j,0≤(x j)^2+(z j)^2-2*(y j)^2 := by
    intro j
    have h := scalar_curvature (hx j) (hy j) (hz j) (hm j) (he j)
    nlinarith only [h,sq_nonneg (x j-z j)]
  have hs := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => hq j)
    (Finset.mem_univ i)
  change (x i)^2+(z i)^2-2*(y i)^2≤heightGap x y z at hs
  linarith

theorem height_gap_of_separation {x y z : ι → ℝ} {m : ι → ℤ} {δ : ℝ}
    (hx : ∀i,0<x i) (hy : ∀i,0<y i) (hz : ∀i,0<z i)
    (hm : ∀i,m i≤0) (he : ∀i,2*y i=x i+z i+(m i:ℝ))
    (hδ : 0≤δ) (hs : ∃i,δ≤|x i-z i|) : δ^2≤2*heightGap x y z := by
  classical
  obtain ⟨i,hi⟩ := hs
  have hsquare := mul_le_mul hi hi hδ (abs_nonneg (x i-z i))
  simp only [←pow_two,sq_abs] at hsquare
  have hsum : (x i-z i)^2≤heightDistance x z :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j-z j)) (Finset.mem_univ i)
  exact hsquare.trans (hsum.trans (height_curvature hx hy hz hm he))

/-- The gluing estimate. A bounds squared distance between the chosen global
angular lifts; H bounds the local potentials. The local predicate identifies
the triples for which the local angular Jensen inequality is available. -/
theorem patch_potentials {x y z : ι → ℝ} {m : ι → ℤ}
    {δ M H A angular ψx ψy ψz : ℝ} {isLocal : Prop}
    (hx : ∀i,0<x i) (hy : ∀i,0<y i) (hz : ∀i,0<z i)
    (hm : ∀i,m i≤0) (he : ∀i,2*y i=x i+z i+(m i:ℝ))
    (hδ : 0<δ) (hδ1 : δ≤1) (hM : 2≤M)
    (hpay : 2*H+A≤(M-2)*δ^2/2)
    (hangular : angular≤A) (hψx : 0≤ψx) (hψz : 0≤ψz) (hψy : ψy≤H)
    (hlocal : isLocal → angular≤ψx+ψz-2*ψy)
    (haway : ¬isLocal → (∃i,m i≠0) ∨ (∃i,δ≤|x i-z i|)) :
    heightDistance x z+angular≤M*heightGap x y z+ψx+ψz-2*ψy := by
  have hc := height_curvature hx hy hz hm he
  have hq := height_gap_nonnegative hx hy hz hm he
  by_cases hl : isLocal
  · have hp := mul_nonneg (show 0≤M-2 by linarith only [hM]) hq
    have ha := hlocal hl
    nlinarith only [hc,hp,ha]
  · have hg : δ^2≤2*heightGap x y z := by
      rcases haway hl with hn | hs
      · have hg1 := height_gap_of_negative_carry hx hy hz hm he hn
        nlinarith only [hg1,hδ,hδ1]
      · exact height_gap_of_separation hx hy hz hm he hδ.le hs
    have hmul := mul_le_mul_of_nonneg_left hg (show 0≤M-2 by linarith only [hM])
    nlinarith only [hc,hmul,hpay,hangular,hψx,hψz,hψy]

/-- A cell-index interface: equal endpoint cells and zero carries force the
midpoint into the same cell; unequal endpoint cells provide a separated
height coordinate. No enumeration of height cells is required. -/
theorem patch_from_cell_indices {x y z : ι → ℝ} {m : ι → ℤ}
    {ix iy iz : ι → κ} {δ M H A angular ψx ψy ψz : ℝ}
    (hx : ∀i,0<x i) (hy : ∀i,0<y i) (hz : ∀i,0<z i)
    (hm : ∀i,m i≤0) (he : ∀i,2*y i=x i+z i+(m i:ℝ))
    (hδ : 0<δ) (hδ1 : δ≤1) (hM : 2≤M)
    (hpay : 2*H+A≤(M-2)*δ^2/2)
    (hangular : angular≤A) (hψx : 0≤ψx) (hψz : 0≤ψz) (hψy : ψy≤H)
    (hmid : (∀i,m i=0) → ix=iz → ix=iy)
    (hsep : ∀i,ix i≠iz i → δ≤|x i-z i|)
    (hloc : ix=iy → iy=iz → (∀i,m i=0) → angular≤ψx+ψz-2*ψy) :
    heightDistance x z+angular≤M*heightGap x y z+ψx+ψz-2*ψy := by
  classical
  apply patch_potentials (isLocal := ix=iz ∧ ∀i,m i=0)
    hx hy hz hm he hδ hδ1 hM hpay hangular hψx hψz hψy
  · rintro ⟨hi,hzero⟩
    have hxy := hmid hzero hi
    exact hloc hxy (hxy.symm.trans hi) hzero
  · intro hn
    by_cases hz : ∀i,m i=0
    · right
      have hi : ix≠iz := by intro hi;exact hn ⟨hi,hz⟩
      have hi' : ∃i,ix i≠iz i := by
        by_contra h
        push Not at h
        exact hi (funext h)
      obtain ⟨i,hi⟩ := hi'
      exact ⟨i,hsep i hi⟩
    · left
      simpa only [not_forall] using hz

def patchedPotential (M : ℝ) (s : ι → ℝ) (ψ : ℝ) : ℝ := M*(∑ i,(s i)^2)+ψ

theorem patchedPotential_gap_identity (M : ℝ) (x y z : ι → ℝ) (ψx ψy ψz : ℝ) :
    patchedPotential M x ψx+patchedPotential M z ψz-2*patchedPotential M y ψy =
      M*heightGap x y z+ψx+ψz-2*ψy := by
  simp only [patchedPotential,heightGap,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum]
  ring

theorem patchedPotential_bounds {M H ψ : ℝ} {s : ι → ℝ}
    (hM : 0≤M) (hs : ∀i,0≤s i ∧ s i≤1) (hψ : 0≤ψ ∧ ψ≤H) :
    0≤patchedPotential M s ψ ∧
      patchedPotential M s ψ≤M*(Fintype.card ι:ℝ)+H := by
  have hsum0 : 0≤∑i,(s i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsum : (∑i,(s i)^2)≤(Fintype.card ι:ℝ) := by
    have h := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => (show (s i)^2≤(1:ℝ) by nlinarith only [(hs i).1,(hs i).2]))
    simpa using h
  unfold patchedPotential
  exact ⟨add_nonneg (mul_nonneg hM hsum0) hψ.1,
    add_le_add (mul_le_mul_of_nonneg_left hsum hM) hψ.2⟩

#print axioms height_curvature
#print axioms height_gap_of_negative_carry
#print axioms patch_potentials
#print axioms patch_from_cell_indices
#print axioms patchedPotential_gap_identity
#print axioms patchedPotential_bounds

end
end Erdos142HeightPatching
