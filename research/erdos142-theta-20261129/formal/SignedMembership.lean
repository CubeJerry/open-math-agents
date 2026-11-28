import SignedCoordinates
namespace Erdos142BlockCertificate.SignedRational.LargeMesh
noncomputable section

lemma microcell_height (i : ℕ) (t : Fin 999998) {s : ℝ}
    (hs₁ : ((i:ℝ)*1000000+1+t.val)/476000000000<s)
    (hs₂ : s<((i:ℝ)*1000000+1+t.val+1)/476000000000) :
    Cell 476000 (1/238000000000) i s := by
  have ht : (t.val:ℝ)+1≤999998 := by exact_mod_cast (show t.val+1≤999998 by have := t.isLt;omega)
  have ht0 : (0:ℝ)≤t.val := by positivity
  constructor <;> linarith only [hs₁,hs₂,ht,ht0]

theorem cells_mem (e : CellIndex) (s a : ℝ)
    (hs₁ : (cellCoords e).1/(476000000000:ℝ)<s)
    (hs₂ : s<((cellCoords e).1+1)/(476000000000:ℝ))
    (ha₁ : (cellCoords e).2/(106624000:ℝ)<a)
    (ha₂ : a<((cellCoords e).2+1)/(106624000:ℝ)) :
    ∃ u, largeGeometry.mem s a u := by
  rcases e with ⟨i,t,k⟩ | ⟨j,t,k⟩ | ⟨j,t,k⟩
  · dsimp only [cellCoords] at hs₁ hs₂ ha₁ ha₂
    push_cast at hs₁ hs₂ ha₁ ha₂
    have hs := microcell_height i t hs₁ hs₂
    have hk' : (k.val:ℤ)+1≤(lowerColumns 1000 i:ℤ) := by
      exact_mod_cast (show k.val+1≤lowerColumns 1000 i by have := k.isLt;omega)
    rw [lowerColumns_cast 1000 i i.isLt] at hk'
    have hk : (k.val:ℝ)+1≤2*((Lnum 1000 i:ℝ)+(Wnum 1000 i:ℝ)) := by exact_mod_cast hk'
    have hk0 : (0:ℝ)≤k.val := by positivity
    refine ⟨a,lower_rectangle_mem i hs ?_⟩
    constructor <;> linarith only [ha₁,ha₂,hk,hk0]
  · dsimp only [cellCoords] at hs₁ hs₂ ha₁ ha₂
    push_cast at hs₁ hs₂ ha₁ ha₂
    have hs : Cell 476000 (1/238000000000) (238000+j) s := by
      apply microcell_height (238000+j) t
      · push_cast;linarith only [hs₁]
      · push_cast;linarith only [hs₂]
    have hk' : (k.val:ℤ)+1≤(positiveColumns 1000 j:ℤ) := by
      exact_mod_cast (show k.val+1≤positiveColumns 1000 j by have := k.isLt;omega)
    rw [positiveColumns_cast 1000 j j.isLt] at hk'
    have hk : (k.val:ℝ)+1≤(Pnum 1000 j:ℝ)+(Vnum 1000 j:ℝ) := by exact_mod_cast hk'
    have hk0 : (0:ℝ)≤k.val := by positivity
    refine ⟨a-1/2,positive_rectangle_mem j hs ?_⟩
    constructor <;> linarith only [ha₁,ha₂,hk,hk0]
  · dsimp only [cellCoords] at hs₁ hs₂ ha₁ ha₂
    push_cast at hs₁ hs₂ ha₁ ha₂
    have hs : Cell 476000 (1/238000000000) (238000+j) s := by
      apply microcell_height (238000+j) t
      · push_cast;linarith only [hs₁]
      · push_cast;linarith only [hs₂]
    have hk' : (k.val:ℤ)+1≤(negativeColumns 1000 j:ℤ) := by
      exact_mod_cast (show k.val+1≤negativeColumns 1000 j by have := k.isLt;omega)
    rw [negativeColumns_cast 1000 j j.isLt] at hk'
    have hk : (k.val:ℝ)+1≤(Mnum 1000 j:ℝ)+(Unum 1000 j:ℝ) := by exact_mod_cast hk'
    have hk0 : (0:ℝ)≤k.val := by positivity
    refine ⟨a,negative_rectangle_mem j hs ?_⟩
    constructor <;> linarith only [ha₁,ha₂,hk,hk0]

#print axioms cells_mem

def cells : CellFamily largeGeometry 476000000000 106624000 CellIndex where
  coords := cellCoords
  injective := cellCoords_injective
  mem := cells_mem


#print axioms cells
end
end Erdos142BlockCertificate.SignedRational.LargeMesh
