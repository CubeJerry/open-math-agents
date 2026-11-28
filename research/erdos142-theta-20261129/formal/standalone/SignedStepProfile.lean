import StepProfile
import SignedUpperExclusion

/-! Finite layered torus geometry with signed interval offsets. -/
namespace Erdos142BlockCertificate

structure SignedValid (d K : ℕ) (T : Widths) : Prop where
  lower : ∀ i : Fin (2*d), T.L i≤1 ∧ T.W i≤1 ∧ 0≤T.L i+T.W i ∧ T.L i+T.W i≤1
  upper : ∀ j : Fin K, T.P j≤1 ∧ T.U j≤1 ∧ T.V j≤1 ∧ T.M j≤1 ∧
    0≤T.P j+T.V j ∧ 0≤T.M j+T.U j
  angularV : ∀ j : Fin K, T.P j+T.U j+2*T.V j ≤ 2
  angularM : ∀ j : Fin K, T.P j+T.U j+2*T.M j ≤ 2
  ll : ∀ i j : Fin (2*d), ∀ b : Fin 2, let t := (i.val+j.val+b.val)/2
    t<K → T.L i+T.L j+T.P t ≤ 1 ∧ T.L i+T.L j+T.U t ≤ 1 ∧
      T.W i+T.W j+T.V t ≤ 1 ∧ T.W i+T.W j+T.M t ≤ 1
  lh : ∀ i : Fin (2*d), ∀ j : Fin K, ∀ b : Fin 2,
    let t := (i.val+j.val+2*d+b.val)/2
    t<K → T.P j+2*T.W i+2*T.V t ≤ 1 ∧ T.P j+2*T.W i+2*T.M t ≤ 1 ∧
      T.M j+2*T.L i+2*T.U t ≤ 1 ∧ T.M j+2*T.L i+2*T.P t ≤ 1

theorem signed_valid_ll {d K : ℕ} {T : Widths} (h : SignedValid d K T)
    {i j t : ℕ} (hi : i<2*d) (hj : j<2*d) (ht : t<K)
    (indices : 2*t≤i+j+1 ∧ i+j≤2*t+1) :
    T.L i+T.L j+T.P t ≤ 1 ∧ T.L i+T.L j+T.U t ≤ 1 ∧
      T.W i+T.W j+T.V t ≤ 1 ∧ T.W i+T.W j+T.M t ≤ 1 := by
  have either : t=(i+j)/2 ∨ t=(i+j+1)/2 := by omega
  rcases either with rfl | rfl
  · simpa only [Nat.add_zero] using h.ll ⟨i,hi⟩ ⟨j,hj⟩ ⟨0,by decide⟩ ht
  · exact h.ll ⟨i,hi⟩ ⟨j,hj⟩ ⟨1,by decide⟩ ht

theorem signed_valid_lh {d K : ℕ} {T : Widths} (h : SignedValid d K T)
    {i j t : ℕ} (hi : i<2*d) (hj : j<K) (ht : t<K)
    (indices : 2*t≤i+j+2*d+1 ∧ i+j+2*d≤2*t+1) :
    T.P j+2*T.W i+2*T.V t ≤ 1 ∧ T.P j+2*T.W i+2*T.M t ≤ 1 ∧
      T.M j+2*T.L i+2*T.U t ≤ 1 ∧ T.M j+2*T.L i+2*T.P t ≤ 1 := by
  have either : t=(i+j+2*d)/2 ∨ t=(i+j+2*d+1)/2 := by omega
  rcases either with rfl | rfl
  · simpa only [Nat.add_zero] using h.lh ⟨i,hi⟩ ⟨j,hj⟩ ⟨0,by decide⟩ ht
  · exact h.lh ⟨i,hi⟩ ⟨j,hj⟩ ⟨1,by decide⟩ ht

lemma signed_valid_lower_real {d K : ℕ} {T : Widths} (h : SignedValid d K T) (i : Fin (2*d)) :
    (T.L i:ℝ)≤1 ∧ (T.W i:ℝ)≤1 ∧ 0≤(T.L i:ℝ)+(T.W i:ℝ) ∧
      (T.L i:ℝ)+(T.W i:ℝ)≤1 := by
  exact_mod_cast h.lower i

lemma signed_valid_upper_real {d K : ℕ} {T : Widths} (h : SignedValid d K T) (j : Fin K) :
    (T.P j:ℝ)≤1 ∧ (T.U j:ℝ)≤1 ∧ (T.V j:ℝ)≤1 ∧ (T.M j:ℝ)≤1 ∧
      0≤(T.P j:ℝ)+(T.V j:ℝ) ∧ 0≤(T.M j:ℝ)+(T.U j:ℝ) := by
  exact_mod_cast h.upper j

lemma signed_valid_ll_real {d K : ℕ} {T : Widths} (h : SignedValid d K T)
    (i j : Fin (2*d)) (t : Fin K)
    (indices : 2*t.val≤i.val+j.val+1 ∧ i.val+j.val≤2*t.val+1) :
    (T.L i:ℝ)+(T.L j:ℝ)+(T.P t:ℝ) ≤ 1 ∧
    (T.L i:ℝ)+(T.L j:ℝ)+(T.U t:ℝ) ≤ 1 ∧
    (T.W i:ℝ)+(T.W j:ℝ)+(T.V t:ℝ) ≤ 1 ∧
    (T.W i:ℝ)+(T.W j:ℝ)+(T.M t:ℝ) ≤ 1 := by
  exact_mod_cast signed_valid_ll h i.isLt j.isLt t.isLt indices

lemma signed_valid_lh_real {d K : ℕ} {T : Widths} (h : SignedValid d K T)
    (i : Fin (2*d)) (j t : Fin K)
    (indices : 2*t.val≤i.val+j.val+2*d+1 ∧ i.val+j.val+2*d≤2*t.val+1) :
    (T.P j:ℝ)+2*(T.W i:ℝ)+2*(T.V t:ℝ) ≤ 1 ∧
    (T.P j:ℝ)+2*(T.W i:ℝ)+2*(T.M t:ℝ) ≤ 1 ∧
    (T.M j:ℝ)+2*(T.L i:ℝ)+2*(T.U t:ℝ) ≤ 1 ∧
    (T.M j:ℝ)+2*(T.L i:ℝ)+2*(T.P t:ℝ) ≤ 1 := by
  exact_mod_cast signed_valid_lh h i.isLt j.isLt t.isLt indices

lemma signed_profile_bounds {d K : ℕ} {T : Widths} {g s a u : ℝ}
    (hd : 0<d) (hK : K≤2*d) (hg : 0≤g) (hT : SignedValid d K T)
    (h : ProfileMem d K T g s a u) :
    0<s ∧ s<1 ∧ |a|<1/2 ∧ |u|<1/2 := by
  have hD : 0<4*d := by omega
  rcases h with ⟨i,hs,ha,rfl⟩ | ⟨j,hs,ha⟩
  · have bs := cell_bounds hD hg (by have hi := i.isLt;omega) hs
    have hw := signed_valid_lower_real hT i
    have aa : |u|<1/2 := lower_arc_bounds_signed hw.1 hw.2.1 ha
    exact ⟨bs.1,bs.2,aa,aa⟩
  · have bs := cell_bounds hD hg (by have hj := j.isLt;omega) hs
    obtain ⟨hP,hU,hV,hM,_,_⟩ := signed_valid_upper_real hT j
    have ba := upper_local_bounds hP hU hV hM ha
    exact ⟨bs.1,bs.2,abs_lt.mpr ⟨ba.2.2.1,ba.2.2.2⟩,
      abs_lt.mpr ⟨ba.1,by linarith only [ba.2.1]⟩⟩

theorem signed_profile_no_upward {d K : ℕ} {T : Widths} {g : ℝ}
    (hd : 0<d) (hK : K≤2*d) (hg : 0≤g) (hT : SignedValid d K T)
    {sx sy sz ax ay az ux uy uz : ℝ} {n : ℤ}
    (hx : ProfileMem d K T g sx ax ux)
    (hy : ProfileMem d K T g sy ay uy)
    (hz : ProfileMem d K T g sz az uz)
    (hs : 2*sy=sx+sz+1) (ha : ax+az-2*ay=(n:ℝ)) : False := by
  have hD : 0<4*d := by omega
  have bx := signed_profile_bounds hd hK hg hT hx
  have bz := signed_profile_bounds hd hK hg hT hz
  have by' := signed_profile_bounds hd hK hg hT hy
  rcases hy with ⟨t,hys,_,_⟩ | ⟨t,hys,hya⟩
  · have syh := cell_low_half hd hg t.isLt hys
    linarith only [hs,syh,bx.1,bz.1]
  · rcases hx with ⟨i,hxs,hxa,_⟩ | ⟨i,hxs,hxa⟩ <;>
      rcases hz with ⟨j,hzs,hza,_⟩ | ⟨j,hzs,hza⟩
    · have indices := cell_up_index hD hg hxs hys hzs hs
      obtain ⟨hLP,hLU,hWV,hWM⟩ := signed_valid_ll_real hT i j t (by omega)
      exact lower_lower_no_up hLP hLU hWV hWM hxa (upperLocal_arc hya) hza ha
    · have indices := cell_up_index hD hg hxs hys hzs hs
      obtain ⟨hPV,hPM,hMU,hMP⟩ := signed_valid_lh_real hT i j t (by omega)
      obtain ⟨_,hU,hV,_,hPVz,hMUz⟩ := signed_valid_upper_real hT j
      exact lower_upper_no_up_of_arc_widths hPVz hMUz hU hV hPV hPM hMU hMP
        hxa (upperLocal_arc hya) (upperLocal_arc hza) ha
    · have hss : 2*sy=sz+sx+1 := by linarith only [hs]
      have has : az+ax-2*ay=(n:ℝ) := by linarith only [ha]
      have indices := cell_up_index hD hg hzs hys hxs hss
      obtain ⟨hPV,hPM,hMU,hMP⟩ := signed_valid_lh_real hT j i t (by omega)
      obtain ⟨_,hU,hV,_,hPVz,hMUz⟩ := signed_valid_upper_real hT i
      exact lower_upper_no_up_of_arc_widths hPVz hMUz hU hV hPV hPM hMU hMP
        hza (upperLocal_arc hya) (upperLocal_arc hxa) has
    · have sxh := cell_high_half hd hg hxs
      have szh := cell_high_half hd hg hzs
      linarith only [hs,sxh,szh,by'.2.1]

theorem signed_profile_angular_or_separated {d K : ℕ} {T : Widths} {g : ℝ}
    (hd : 0<d) (hg : 0≤g) (hT : SignedValid d K T)
    {sx sy sz ax ay az ux uy uz : ℝ} {n : ℤ}
    (hx : ProfileMem d K T g sx ax ux)
    (hy : ProfileMem d K T g sy ay uy)
    (hz : ProfileMem d K T g sz az uz)
    (hs : 2*sy=sx+sz) (ha : ax+az-2*ay=(n:ℝ)) :
    (ax-az)^2 ≤ 4*(ux^2+uz^2-2*uy^2) ∨ g≤|sx-sz| := by
  have hD : 0<4*d := by omega
  rcases hx with ⟨i,hxs,hxa,hxu⟩ | ⟨i,hxs,hxa⟩ <;>
    rcases hz with ⟨j,hzs,hza,hzu⟩ | ⟨j,hzs,hza⟩
  · by_cases eq : i=j
    · subst j
      have hys := cell_midpoint hxs hzs hs
      obtain ⟨hya,hyu⟩ := profile_at_lower_cell hd hg i.isLt hys hy
      left
      rw [hxu,hzu,hyu]
      exact lower_width_jensen (signed_valid_lower_real hT i).2.2.2 hxa hya hza ha
    · right
      exact cell_separated hD (by exact fun h => eq (Fin.ext h)) hxs hzs
  · right
    exact cell_separated hD (by have hi := i.isLt;omega) hxs hzs
  · right
    exact cell_separated hD (by have hj := j.isLt;omega) hxs hzs
  · by_cases eq : i=j
    · subst j
      have hys := cell_midpoint hxs hzs hs
      have hya := profile_at_upper_cell hd hg hys hy
      obtain ⟨hP,hU,hV,hM,_,_⟩ := signed_valid_upper_real hT i
      have hA : (T.P i:ℝ)+(T.U i:ℝ)+2*(T.V i:ℝ)≤2 := by exact_mod_cast hT.angularV i
      have hB : (T.P i:ℝ)+(T.U i:ℝ)+2*(T.M i:ℝ)≤2 := by exact_mod_cast hT.angularM i
      exact Or.inl (upper_width_jensen hP hU hV hM hA hB hxa hya hza ha)
    · right
      apply cell_separated hD _ hxs hzs
      intro h
      exact eq (Fin.ext (by omega))

def signedProfileGeometry {d K : ℕ} (T : Widths) (hT : SignedValid d K T)
    (hd : 0<d) (hK : K≤2*d) (g : ℝ) (hg : 0<g) (hg1 : g≤1) : Geometry where
  mem := ProfileMem d K T g
  separation := g
  separation_pos := hg
  separation_le_one := hg1
  bounds := signed_profile_bounds hd hK hg.le hT
  no_upward := signed_profile_no_upward hd hK hg.le hT
  angular_or_separated := signed_profile_angular_or_separated hd hg.le hT

#print axioms signedProfileGeometry
#print axioms signed_profile_no_upward
#print axioms signed_profile_angular_or_separated

end Erdos142BlockCertificate
