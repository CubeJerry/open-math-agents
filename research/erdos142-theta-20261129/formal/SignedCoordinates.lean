import SignedRectangles
namespace Erdos142BlockCertificate.SignedRational.LargeMesh
noncomputable section

private lemma separate_columns (B V M U k l : ℤ)
    (hV : V≤B) (hU : U≤B) (hk : 0≤k) (hl : l<M+U) :
    B-V+k≠-B-M+l := by omega

theorem cellCoords_injective : Function.Injective cellCoords := by
  intro e f he
  rcases e with ⟨i,t,k⟩ | ⟨i,t,k⟩ | ⟨i,t,k⟩ <;>
    rcases f with ⟨i',t',k'⟩ | ⟨i',t',k'⟩ | ⟨i',t',k'⟩
  all_goals
    have hr := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    dsimp only [cellCoords] at hr hc
    have hi := i.isLt
    have hi' := i'.isLt
    have ht := t.isLt
    have ht' := t'.isLt
  · have ii : i=i' := Fin.ext (by omega)
    subst i'
    have tt : t=t' := Fin.ext (by omega)
    subst t'
    have kk : k=k' := Fin.ext (by omega)
    subst k';rfl
  · omega
  · omega
  · omega
  · have ii : i=i' := Fin.ext (by omega)
    subst i'
    have tt : t=t' := Fin.ext (by omega)
    subst t'
    have kk : k=k' := Fin.ext (by omega)
    subst k';rfl
  · have hv := (upper_numerators 1000 i hi).2.2.1
    have hu := (upper_numerators 1000 i' hi').2.1
    norm_num at hv hu
    have hk : (k'.val:ℤ)<(negativeColumns 1000 i':ℤ) := by exact_mod_cast k'.isLt
    rw [negativeColumns_cast 1000 i' hi'] at hk
    have hk0 : (0:ℤ)≤k.val := Int.natCast_nonneg _
    exact False.elim ((separate_columns 26656000 _ _ _ _ _ hv hu hk0 hk) hc)
  · omega
  · have hu := (upper_numerators 1000 i hi).2.1
    have hv := (upper_numerators 1000 i' hi').2.2.1
    norm_num at hv hu
    have hk : (k.val:ℤ)<(negativeColumns 1000 i:ℤ) := by exact_mod_cast k.isLt
    rw [negativeColumns_cast 1000 i hi] at hk
    have hk0 : (0:ℤ)≤k'.val := Int.natCast_nonneg _
    exact False.elim ((separate_columns 26656000 _ _ _ _ _ hv hu hk0 hk) hc.symm)
  · have ii : i=i' := Fin.ext (by omega)
    subst i'
    have tt : t=t' := Fin.ext (by omega)
    subst t'
    have kk : k=k' := Fin.ext (by omega)
    subst k';rfl

#print axioms cellCoords_injective


end
end Erdos142BlockCertificate.SignedRational.LargeMesh
