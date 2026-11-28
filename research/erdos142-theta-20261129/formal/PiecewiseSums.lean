import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace Erdos142BlockCertificate

def affineSum2 (n : ℕ) (A B : ℤ) : ℤ :=
  2*(n:ℤ)*A+B*(n:ℤ)*((n:ℤ)-1)

theorem twice_sum_affine (n : ℕ) (A B : ℤ) :
    2*(∑ i ∈ Finset.range n, (A+B*(i:ℤ)))=affineSum2 n A B := by
  induction n with
  | zero => simp [affineSum2]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    dsimp [affineSum2] at ih ⊢
    nlinarith only [ih]

theorem sum_piecewise_lt (n k : ℕ) (hk : k≤n) (f g : ℕ→ℤ) :
    (∑ i ∈ Finset.range n, (if i<k then f i else g i))=
      (∑ i ∈ Finset.range k, f i)+
        (∑ i ∈ Finset.range n, g i)-(∑ i ∈ Finset.range k, g i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add,Finset.sum_range_add g]
  have hprefix : (∑ i ∈ Finset.range k, (if i<k then f i else g i))=
      ∑ i ∈ Finset.range k, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [if_pos (Finset.mem_range.mp hi)]
  have hsuffix : (∑ i ∈ Finset.range m, (if k+i<k then f (k+i) else g (k+i)))=
      ∑ i ∈ Finset.range m, g (k+i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [if_neg (show ¬k+i<k by omega)]
  rw [hprefix,hsuffix]
  ring

theorem twice_sum_piecewise_affine (n k : ℕ) (hk : k≤n) (A B C D : ℤ) :
    2*(∑ i ∈ Finset.range n, (if i<k then A+B*(i:ℤ) else C+D*(i:ℤ)))=
      affineSum2 k A B+affineSum2 n C D-affineSum2 k C D := by
  rw [sum_piecewise_lt n k hk]
  have h1 := twice_sum_affine k A B
  have h2 := twice_sum_affine n C D
  have h3 := twice_sum_affine k C D
  linarith only [h1,h2,h3]

#print axioms twice_sum_piecewise_affine

end Erdos142BlockCertificate
