import SignedRationalProfile
import SignedCounts
import GridDensity

namespace Erdos142BlockCertificate.SignedRational.LargeMesh
noncomputable section

def largeGeometry : Geometry :=
  geometry 1000 (by decide) (1/238000000000) (by norm_num) (by norm_num)

def potentialCoeff : ℕ := 339864000000000000000002

theorem potentialCoeff_ge_two : 2≤(potentialCoeff:ℝ) := by norm_num [potentialCoeff]

theorem potentialCoeff_pays : 6≤((potentialCoeff:ℝ)-2)*largeGeometry.separation^2 := by
  norm_num [potentialCoeff,largeGeometry,geometry,signedProfileGeometry]

theorem lower_rectangle_mem (i : Fin 238000) {s a : ℝ}
    (hs : Cell 476000 (1/238000000000) i s)
    (ha : -(2*(Lnum 1000 i:ℝ))/106624000<a ∧ a<(2*(Wnum 1000 i:ℝ))/106624000) :
    largeGeometry.mem s a a := by
  change ProfileMem 119000 200000 (widths 1000) (1/238000000000) s a a
  refine Or.inl ⟨i,hs,?_,rfl⟩
  dsimp only [widths,LowerArc]
  push_cast
  constructor <;> linarith only [ha.1,ha.2]

theorem positive_rectangle_mem (j : Fin 200000) {s a : ℝ}
    (hs : Cell 476000 (1/238000000000) (238000+j) s)
    (ha : (26656000-(Vnum 1000 j:ℝ))/106624000<a ∧
      a<(26656000+(Pnum 1000 j:ℝ))/106624000) :
    largeGeometry.mem s a (a-1/2) := by
  change ProfileMem 119000 200000 (widths 1000) (1/238000000000) s a (a-1/2)
  refine Or.inr ⟨j,hs,Or.inl ?_⟩
  dsimp only [widths]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> linarith only [ha.1,ha.2]

theorem negative_rectangle_mem (j : Fin 200000) {s a : ℝ}
    (hs : Cell 476000 (1/238000000000) (238000+j) s)
    (ha : (-26656000-(Mnum 1000 j:ℝ))/106624000<a ∧
      a<(-26656000+(Unum 1000 j:ℝ))/106624000) :
    largeGeometry.mem s a a := by
  change ProfileMem 119000 200000 (widths 1000) (1/238000000000) s a a
  refine Or.inr ⟨j,hs,Or.inr ?_⟩
  dsimp only [widths]
  push_cast
  refine ⟨?_,?_,rfl⟩ <;> linarith only [ha.1,ha.2]

abbrev LowerIndex := Σ i : Fin 238000, Fin 999998 × Fin (lowerColumns 1000 i)
abbrev PositiveIndex := Σ j : Fin 200000, Fin 999998 × Fin (positiveColumns 1000 j)
abbrev NegativeIndex := Σ j : Fin 200000, Fin 999998 × Fin (negativeColumns 1000 j)
abbrev CellIndex := LowerIndex ⊕ PositiveIndex ⊕ NegativeIndex

def cellCoords : CellIndex → ℤ × ℤ
  | Sum.inl ⟨i,t,k⟩ => ((i.val:ℤ)*1000000+1+t.val, -2*Lnum 1000 i+k.val)
  | Sum.inr (Sum.inl ⟨j,t,k⟩) =>
      (((j.val:ℤ)+238000)*1000000+1+t.val,26656000-Vnum 1000 j+k.val)
  | Sum.inr (Sum.inr ⟨j,t,k⟩) =>
      (((j.val:ℤ)+238000)*1000000+1+t.val,-26656000-Mnum 1000 j+k.val)


#print axioms lower_rectangle_mem
#print axioms positive_rectangle_mem
#print axioms negative_rectangle_mem
end
end Erdos142BlockCertificate.SignedRational.LargeMesh
