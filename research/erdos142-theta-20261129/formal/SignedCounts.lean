import SignedNumerators
import PiecewiseSums
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos142BlockCertificate.SignedRational

def totalColumnsInt (t : ℕ) : ℤ :=
  (∑ i ∈ Finset.range (238*t), (2*(Lnum t i+Wnum t i)))+
    (∑ j ∈ Finset.range (200*t), (Pnum t j+Unum t j+Vnum t j+Mnum t j))

theorem totalColumnsInt_eq (t : ℕ) :
    totalColumnsInt t=15433824*(t:ℤ)^2-71444*(t:ℤ) := by
  have hL : 2*(∑ i ∈ Finset.range (238*t), Lnum t i)=affineSum2 (238*t) 0 69 := by
    simpa only [Lnum,zero_add] using twice_sum_affine (238*t) 0 69
  have hW : 2*(∑ i ∈ Finset.range (238*t), Wnum t i)=
      affineSum2 (200*t) (2856*t) 50+affineSum2 (238*t) (26656*t-69) (-69)-
        affineSum2 (200*t) (26656*t-69) (-69) := by
    have he : (∑ i ∈ Finset.range (238*t), Wnum t i)=
        ∑ i ∈ Finset.range (238*t),
          (if i<200*t then 2856*(t:ℤ)+50*(i:ℤ) else (26656*(t:ℤ)-69)+(-69)*(i:ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Wnum_piecewise]
      split_ifs <;> ring
    rw [he]
    exact twice_sum_piecewise_affine _ _ (by omega) _ _ _ _
  have hP : 2*(∑ j ∈ Finset.range (200*t), Pnum t j)=
      affineSum2 (100*t) (2856*t) 100+affineSum2 (200*t) (26656*t-138) (-138)-
        affineSum2 (100*t) (26656*t-138) (-138) := by
    have he : (∑ j ∈ Finset.range (200*t), Pnum t j)=
        ∑ j ∈ Finset.range (200*t),
          (if j<100*t then 2856*(t:ℤ)+100*(j:ℤ) else (26656*(t:ℤ)-138)+(-138)*(j:ℤ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Pnum_piecewise]
      dsimp [Unum]
      split_ifs <;> ring
    rw [he]
    exact twice_sum_piecewise_affine _ _ (by omega) _ _ _ _
  have hU : 2*(∑ j ∈ Finset.range (200*t), Unum t j)=
      affineSum2 (200*t) (26656*t-138) (-138) := by
    have he : (∑ j ∈ Finset.range (200*t), Unum t j)=
        ∑ j ∈ Finset.range (200*t), ((26656*(t:ℤ)-138)+(-138)*(j:ℤ)) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [Unum]
      ring
    rw [he]
    exact twice_sum_affine _ _ _
  have hV : 2*(∑ j ∈ Finset.range (200*t), Vnum t j)=
      affineSum2 (76*t) (11900*t) 19+affineSum2 (200*t) (20944*t-100) (-100)-
        affineSum2 (76*t) (20944*t-100) (-100) := by
    have he : (∑ j ∈ Finset.range (200*t), Vnum t j)=
        ∑ j ∈ Finset.range (200*t),
          (if j<76*t then 11900*(t:ℤ)+19*(j:ℤ) else (20944*(t:ℤ)-100)+(-100)*(j:ℤ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Vnum_piecewise]
      split_ifs <;> ring
    rw [he]
    exact twice_sum_piecewise_affine _ _ (by omega) _ _ _ _
  have hM : 2*(∑ j ∈ Finset.range (200*t), Mnum t j)=
      affineSum2 (48*t) (6188*t) 138+
        2*(∑ j ∈ Finset.range (200*t), Vnum t j)-affineSum2 (48*t) (11900*t) 19 := by
    simp_rw [Mnum_piecewise]
    rw [sum_piecewise_lt _ _ (by omega)]
    have hfirst := twice_sum_affine (48*t) (6188*(t:ℤ)) 138
    have he : (∑ j ∈ Finset.range (48*t), Vnum t j)=
        ∑ j ∈ Finset.range (48*t), (11900*(t:ℤ)+19*(j:ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Vnum_piecewise,if_pos (by have := Finset.mem_range.mp hj;omega)]
    have hsmall := twice_sum_affine (48*t) (11900*(t:ℤ)) 19
    rw [←he] at hsmall
    linarith only [hfirst,hsmall]
  dsimp [totalColumnsInt]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  dsimp [affineSum2] at hL hW hP hU hV hM
  nlinarith only [hL,hW,hP,hU,hV,hM]

def lowerColumns (t i : ℕ) : ℕ := (2*(Lnum t i+Wnum t i)).toNat
def positiveColumns (t j : ℕ) : ℕ := (Pnum t j+Vnum t j).toNat
def negativeColumns (t j : ℕ) : ℕ := (Mnum t j+Unum t j).toNat

theorem lowerColumns_cast (t i : ℕ) (hi : i<238*t) :
    (lowerColumns t i:ℤ)=2*(Lnum t i+Wnum t i) :=
  Int.toNat_of_nonneg (by have h := (lower_numerators t i hi).2.2.1;omega)

theorem positiveColumns_cast (t j : ℕ) (hj : j<200*t) :
    (positiveColumns t j:ℤ)=Pnum t j+Vnum t j :=
  Int.toNat_of_nonneg (upper_numerators t j hj).2.2.2.2.1

theorem negativeColumns_cast (t j : ℕ) (hj : j<200*t) :
    (negativeColumns t j:ℤ)=Mnum t j+Unum t j :=
  Int.toNat_of_nonneg (upper_numerators t j hj).2.2.2.2.2

def columnCount (t : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (238*t), lowerColumns t i)+
    (∑ j ∈ Finset.range (200*t), (positiveColumns t j+negativeColumns t j))

theorem columnCount_cast (t : ℕ) : (columnCount t:ℤ)=totalColumnsInt t := by
  unfold columnCount totalColumnsInt
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    exact lowerColumns_cast t i (Finset.mem_range.mp hi)
  · apply Finset.sum_congr rfl
    intro j hj
    rw [positiveColumns_cast t j (Finset.mem_range.mp hj),
      negativeColumns_cast t j (Finset.mem_range.mp hj)]
    ring

theorem columnCount_1000 : columnCount 1000=15433752556000 := by
  have h := columnCount_cast 1000
  rw [totalColumnsInt_eq] at h
  norm_num at h
  exact_mod_cast h

#print axioms totalColumnsInt_eq
#print axioms columnCount_1000

end Erdos142BlockCertificate.SignedRational
