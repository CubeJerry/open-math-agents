import SignedCounts
import GridDensity

namespace Erdos142BlockCertificate

/-- Count three families of rectangles before substituting a large mesh size. -/
theorem card_three_rectangles (l u R : ℕ) (f g h : ℕ → ℕ) :
    Fintype.card ((Σ i : Fin l, Fin R × Fin (f i)) ⊕
      (Σ j : Fin u, Fin R × Fin (g j)) ⊕
      (Σ j : Fin u, Fin R × Fin (h j))) =
      R*((∑ i ∈ Finset.range l, f i)+
        (∑ j ∈ Finset.range u, (g j+h j))) := by
  classical
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  simp only [Finset.sum_range,Finset.mul_sum,Finset.sum_add_distrib,mul_add]

#print axioms card_three_rectangles

theorem natCard_three_rectangles (l u R : ℕ) (f g h : ℕ → ℕ) :
    Nat.card ((Σ i : Fin l, Fin R × Fin (f i)) ⊕
      (Σ j : Fin u, Fin R × Fin (g j)) ⊕
      (Σ j : Fin u, Fin R × Fin (h j))) =
      R*((∑ i ∈ Finset.range l, f i)+
        (∑ j ∈ Finset.range u, (g j+h j))) := by
  rw [Nat.card_eq_fintype_card]
  exact card_three_rectangles l u R f g h

#print axioms natCard_three_rectangles

namespace SignedRational

/-- Keep the refinement scale symbolic while unfolding its sum definition. -/
theorem natCard_signed_rectangles (t R : ℕ) :
    Nat.card ((Σ i : Fin (238*t), Fin R × Fin (lowerColumns t i)) ⊕
      (Σ j : Fin (200*t), Fin R × Fin (positiveColumns t j)) ⊕
      (Σ j : Fin (200*t), Fin R × Fin (negativeColumns t j))) =
      R*columnCount t :=
  natCard_three_rectangles (238*t) (200*t) R
    (lowerColumns t) (positiveColumns t) (negativeColumns t)

#print axioms natCard_signed_rectangles

end SignedRational

end Erdos142BlockCertificate
