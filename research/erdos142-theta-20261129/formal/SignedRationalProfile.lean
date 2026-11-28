import SignedStepProfile
import SignedNumerators

namespace Erdos142BlockCertificate.SignedRational

def widths (t : ℕ) : Widths where
  L i := (Lnum t i:ℚ)/(26656*(t:ℚ))
  W i := (Wnum t i:ℚ)/(26656*(t:ℚ))
  P i := (Pnum t i:ℚ)/(26656*(t:ℚ))
  U i := (Unum t i:ℚ)/(26656*(t:ℚ))
  V i := (Vnum t i:ℚ)/(26656*(t:ℚ))
  M i := (Mnum t i:ℚ)/(26656*(t:ℚ))

private lemma div_bound {x q : ℚ} (hq : 0<q) (h : x≤q) : x/q≤1 := by
  rw [div_le_iff₀ hq]
  simpa using h

private lemma div_sum_nonneg {x y q : ℚ} (hq : 0<q) (h : 0≤x+y) :
    0≤x/q+y/q := by
  rw [←add_div]
  exact div_nonneg h hq.le

private lemma div_three_bound {x y z q : ℚ} (hq : 0<q) (h : x+y+z≤q) :
    x/q+y/q+z/q≤1 := by
  simpa only [add_div] using div_bound hq h

private lemma div_mixed_bound {x y z q : ℚ} (hq : 0<q) (h : x+2*y+2*z≤q) :
    x/q+2*(y/q)+2*(z/q)≤1 := by
  simpa only [add_div,mul_div_assoc] using div_bound hq h

private lemma div_angular_bound {x y z q : ℚ} (hq : 0<q) (h : x+y+2*z≤2*q) :
    x/q+y/q+2*(z/q)≤2 := by
  have h' : (x+y+2*z)/q≤2 := (div_le_iff₀ hq).mpr h
  simpa only [add_div,mul_div_assoc] using h'

theorem widths_valid (t : ℕ) (ht : 0<t) : SignedValid (119*t) (200*t) (widths t) := by
  have hq : (0:ℚ)<26656*(t:ℚ) := by
    have : (0:ℚ)<t := by exact_mod_cast ht
    positivity
  constructor
  · intro i
    have hi : i.val<238*t := by have := i.isLt;omega
    have h : (Lnum t i:ℚ)≤26656*(t:ℚ) ∧ (Wnum t i:ℚ)≤26656*(t:ℚ) ∧
        0≤(Lnum t i:ℚ)+(Wnum t i:ℚ) ∧
        (Lnum t i:ℚ)+(Wnum t i:ℚ)≤26656*(t:ℚ) := by
      exact_mod_cast lower_numerators t i hi
    dsimp only [widths]
    refine ⟨div_bound hq h.1,div_bound hq h.2.1,div_sum_nonneg hq h.2.2.1,?_⟩
    simpa only [add_div] using div_bound hq h.2.2.2
  · intro j
    have h : (Pnum t j:ℚ)≤26656*(t:ℚ) ∧ (Unum t j:ℚ)≤26656*(t:ℚ) ∧
        (Vnum t j:ℚ)≤26656*(t:ℚ) ∧ (Mnum t j:ℚ)≤26656*(t:ℚ) ∧
        0≤(Pnum t j:ℚ)+(Vnum t j:ℚ) ∧ 0≤(Mnum t j:ℚ)+(Unum t j:ℚ) := by
      exact_mod_cast upper_numerators t j j.isLt
    rcases h with ⟨hP,hU,hV,hM,hPV,hMU⟩
    exact ⟨div_bound hq hP,div_bound hq hU,div_bound hq hV,div_bound hq hM,
      div_sum_nonneg hq hPV,div_sum_nonneg hq hMU⟩
  · intro j
    apply div_angular_bound hq
    have h : (Pnum t j:ℚ)+(Unum t j:ℚ)+2*(Vnum t j:ℚ)≤53312*(t:ℚ) := by
      exact_mod_cast (angular_numerators t j).1
    linarith only [h]
  · intro j
    apply div_angular_bound hq
    have h : (Pnum t j:ℚ)+(Unum t j:ℚ)+2*(Mnum t j:ℚ)≤53312*(t:ℚ) := by
      exact_mod_cast (angular_numerators t j).2
    linarith only [h]
  · intro i j b k _hk
    have hi : i.val+j.val≤2*k+1 := by dsimp [k];omega
    have h : (Lnum t i:ℚ)+(Lnum t j:ℚ)+(Pnum t k:ℚ)≤26656*(t:ℚ) ∧
        (Lnum t i:ℚ)+(Lnum t j:ℚ)+(Unum t k:ℚ)≤26656*(t:ℚ) ∧
        (Wnum t i:ℚ)+(Wnum t j:ℚ)+(Vnum t k:ℚ)≤26656*(t:ℚ) ∧
        (Wnum t i:ℚ)+(Wnum t j:ℚ)+(Mnum t k:ℚ)≤26656*(t:ℚ) := by
      exact_mod_cast ll_numerators t i j k hi
    exact ⟨div_three_bound hq h.1,div_three_bound hq h.2.1,
      div_three_bound hq h.2.2.1,div_three_bound hq h.2.2.2⟩
  · intro i j b k _hk
    have hi : i.val+j.val+238*t≤2*k+1 := by dsimp [k];omega
    have h : (Pnum t j:ℚ)+2*(Wnum t i:ℚ)+2*(Vnum t k:ℚ)≤26656*(t:ℚ) ∧
        (Pnum t j:ℚ)+2*(Wnum t i:ℚ)+2*(Mnum t k:ℚ)≤26656*(t:ℚ) ∧
        (Mnum t j:ℚ)+2*(Lnum t i:ℚ)+2*(Unum t k:ℚ)≤26656*(t:ℚ) ∧
        (Mnum t j:ℚ)+2*(Lnum t i:ℚ)+2*(Pnum t k:ℚ)≤26656*(t:ℚ) := by
      exact_mod_cast lh_numerators t i j k hi
    exact ⟨div_mixed_bound hq h.1,div_mixed_bound hq h.2.1,
      div_mixed_bound hq h.2.2.1,div_mixed_bound hq h.2.2.2⟩

def geometry (t : ℕ) (ht : 0<t) (g : ℝ) (hg : 0<g) (hg1 : g≤1) : Geometry :=
  signedProfileGeometry (widths t) (widths_valid t ht) (by omega) (by omega) g hg hg1

#print axioms widths_valid
#print axioms geometry

end Erdos142BlockCertificate.SignedRational
