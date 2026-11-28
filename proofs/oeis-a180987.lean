import OMAStatements.S_oeis_a180987
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card

/-!
# A strict-column Ferrers bijection

Source: https://oeis.org/A180987
Related weak-column count: https://oeis.org/A180986
Conjecture: R. J. Mathar, 2010.
Canonical Lean statement: @timlantin, pending PR42801.
Proof: @CubeJerry with Codex / GPT-6.2-Astra assistance.

Karl W. Heuer's 2014 explanation of the weak Ferrers count is a prior
ingredient. We give a direct bijection for the strict-column identity.
Opposite row and column lexicographic orders force every column to be a
prefix of ones. Strictly increasing column heights h_j in [0,n] correspond
to weakly increasing heights h_j-j in [0,n-k+1]. Complementing the weak
matrix gives exactly the opposite lexicographic directions in A180986.
No external proof code or unverified finite computation is used.
-/

namespace A180987Proof
def Heights (n k : ℕ) := {h : Fin k → Fin (n + 1) // Monotone h}
def StrictHeights (n k : ℕ) := {h : Fin k → Fin (n + 1) // StrictMono h}
end A180987Proof

namespace A180987Proof

lemma lex_earlier {n : ℕ} (x y : Fin n → Bool)
    (hxy : toLex x ≤ toLex y) (j : Fin n) (hj : y j < x j) :
    ∃ i : Fin n, i < j ∧ x i < y i := by
  have hne : toLex x ≠ toLex y := by
    intro h
    exact hj.ne (congrFun h j).symm
  have hlt : toLex x < toLex y := lt_of_le_of_ne hxy hne
  obtain ⟨i, heq, hi⟩ := hlt
  refine ⟨i, ?_, hi⟩
  by_contra h
  have hji : j ≤ i := le_of_not_gt h
  rcases lt_or_eq_of_le hji with hji | hji
  · exact hj.ne (heq j hji).symm
  · subst i
    exact lt_asymm hi hj

lemma columns_antitone {n k : ℕ} (M : Fin n → Fin k → Bool)
    (hrow : ∀ i i' : Fin n, i < i' → toLex (M i') ≤ toLex (M i))
    (hcol : ∀ j j' : Fin k, j < j' →
      toLex (fun i => M i j) ≤ toLex (fun i => M i j')) :
    ∀ j, Antitone (fun i => M i j) := by
  have aux : ∀ t : ℕ, ∀ j : Fin k, j.val = t →
      ∀ a b : Fin n, a ≤ b → M b j ≤ M a j := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j hj a b hab
      by_contra hbad
      have hlt : M a j < M b j := lt_of_not_ge hbad
      have hab' : a < b := lt_of_le_of_ne hab (by
        intro h
        exact hlt.ne (congrArg (fun i => M i j) h))
      obtain ⟨q, hqj, hq⟩ := lex_earlier (M b) (M a) (hrow a b hab') j hlt
      have ha : M a j < M a q := by
        rw [(Bool.lt_iff.mp hlt).1, (Bool.lt_iff.mp hq).2]
        decide
      obtain ⟨r, hra, hr⟩ := lex_earlier (fun i => M i q) (fun i => M i j)
        (hcol q j hqj) a ha
      have hmono := ih q.val (by omega) q rfl r a hra.le
      rw [(Bool.lt_iff.mp hq).2, (Bool.lt_iff.mp hr).1] at hmono
      exact (by decide : ¬ ((true : Bool) ≤ false)) hmono
  intro j a b hab
  exact aux j.val j rfl a b hab

lemma lex_not_lt {n : ℕ} (x y : Fin n → Bool) (hxy : toLex x < toLex y) :
    toLex (fun i => !y i) < toLex (fun i => !x i) := by
  obtain ⟨i, heq, hi⟩ := hxy
  change x i < y i at hi
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    exact congrArg Bool.not (heq j hj).symm
  · change (!y i) < (!x i)
    rw [(Bool.lt_iff.mp hi).1, (Bool.lt_iff.mp hi).2]
    decide

lemma lex_not_le {n : ℕ} (x y : Fin n → Bool) (hxy : toLex x ≤ toLex y) :
    toLex (fun i => !y i) ≤ toLex (fun i => !x i) := by
  rcases lt_or_eq_of_le hxy with hlt | heq
  · exact (lex_not_lt x y hlt).le
  · have heq' : x = y := heq
    subst y
    exact le_rfl

end A180987Proof

namespace A180987Proof

theorem exists_cut {n : ℕ} (f : Fin n → Bool) (hf : Antitone f) :
    ∃ h : Fin (n+1), ∀ i, f i = decide (i.val < h.val) := by
  classical
  by_cases hex : ∃ j : ℕ, ∃ hj : j < n, f ⟨j,hj⟩ = false
  · obtain ⟨hq, hqf⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, by omega⟩, ?_⟩
    intro i
    by_cases hi : i.val < Nat.find hex
    · have hfi : f i ≠ false := by
        intro hh
        apply Nat.find_min hex hi
        exact ⟨i.isLt, by simpa using hh⟩
      have htrue : f i = true := by cases h : f i <;> simp_all
      simp [hi, htrue]
    · have hle : (⟨Nat.find hex, hq⟩ : Fin n) ≤ i := by
        change Nat.find hex ≤ i.val
        omega
      have hm := hf hle
      rw [hqf] at hm
      have hfalse : f i = false := le_antisymm hm (by exact Bool.false_le _)
      simp [hi, hfalse]
  · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
    intro i
    have hfi : f i ≠ false := by
      intro hh
      exact hex ⟨i.val, i.isLt, by simpa using hh⟩
    have htrue : f i = true := by cases h : f i <;> simp_all
    simp [htrue, i.isLt]

end A180987Proof

namespace A180987Proof

def prefixCol {n : ℕ} (h : Fin (n+1)) (i : Fin n) : Bool := decide (i.val < h.val)

private lemma prefix_lt_of_lt {n : ℕ} {h g : Fin (n+1)} (hh : h < g) :
    toLex (prefixCol h) < toLex (prefixCol g) := by
  have hhn : h.val < n := by omega
  let i : Fin n := ⟨h.val, hhn⟩
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    have hjh : j.val < h.val := hj
    have hjg : j.val < g.val := by omega
    simp [prefixCol, hjh, hjg]
  · change prefixCol h i < prefixCol g i
    rw [Bool.lt_iff]
    simp [prefixCol, i, show h.val < g.val from hh]

lemma prefix_lex_lt {n : ℕ} {h g : Fin (n+1)} :
    toLex (prefixCol h) < toLex (prefixCol g) ↔ h < g := by
  refine ⟨?_, prefix_lt_of_lt⟩
  intro hh
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hgh | hgh
  · exact lt_asymm hh (prefix_lt_of_lt hgh)
  · subst g
    exact lt_irrefl _ hh

lemma prefix_lex_le {n : ℕ} {h g : Fin (n+1)} :
    toLex (prefixCol h) ≤ toLex (prefixCol g) ↔ h ≤ g := by
  constructor
  · intro hh
    by_contra hn
    exact (not_lt_of_ge hh) (prefix_lt_of_lt (lt_of_not_ge hn))
  · intro hh
    by_contra hn
    exact (not_lt_of_ge hh) (prefix_lex_lt.mp (lt_of_not_ge hn))

lemma prefix_injective {n : ℕ} : Function.Injective (@prefixCol n) := by
  intro h g hh
  apply le_antisymm
  · apply prefix_lex_le.mp
    exact le_of_eq (congrArg toLex hh)
  · apply prefix_lex_le.mp
    exact le_of_eq (congrArg toLex hh.symm)

lemma exists_prefix {n : ℕ} (f : Fin n → Bool) (hf : Antitone f) :
    ∃ h : Fin (n+1), f = prefixCol h := by
  obtain ⟨h, hh⟩ := exists_cut f hf
  exact ⟨h, funext hh⟩

end A180987Proof

namespace A180987Proof

private lemma pointwise_lex_le {n : ℕ} {x y : Fin n → Bool}
    (h : ∀ i, x i ≤ y i) : toLex x ≤ toLex y := by
  by_contra hn
  obtain ⟨i, _, hi⟩ := lt_of_not_ge hn
  exact (not_lt_of_ge (h i)) hi

private def prefixMatrix {n k : ℕ} (h : Fin k → Fin (n+1))
    (i : Fin n) (j : Fin k) : Bool := prefixCol (h j) i

private lemma prefixMatrix_rows {n k : ℕ} (h : Fin k → Fin (n+1))
    (i i' : Fin n) (hii : i < i') :
    toLex (prefixMatrix h i') ≤ toLex (prefixMatrix h i) := by
  apply pointwise_lex_le
  intro j
  simp only [prefixMatrix, prefixCol, Bool.le_iff_imp, decide_eq_true_eq]
  omega

private def StrictMatrices (n k : ℕ) :=
  {M : Fin n → Fin k → Bool //
    (∀ i i', i < i' → toLex (M i') ≤ toLex (M i)) ∧
    (∀ j j', j < j' → toLex (fun i => M i j) < toLex (fun i => M i j'))}

private def WeakMatrices (n k : ℕ) :=
  {M : Fin n → Fin k → Bool //
    (∀ i i', i < i' → toLex (M i) ≤ toLex (M i')) ∧
    (∀ j j', j < j' → toLex (fun i => M i j') ≤ toLex (fun i => M i j))}

private def strictMatrix {n k : ℕ} (h : StrictHeights n k) : StrictMatrices n k :=
  ⟨prefixMatrix h.1, prefixMatrix_rows h.1, fun j j' hj =>
    (prefix_lex_lt).2 (h.2 hj)⟩

private def weakMatrix {n k : ℕ} (h : Heights n k) : WeakMatrices n k :=
  ⟨fun i j => !prefixMatrix h.1 i j,
    (fun i i' hii => lex_not_le _ _ (prefixMatrix_rows h.1 i i' hii)),
    (fun j j' hj => lex_not_le _ _ ((prefix_lex_le).2 (h.2 hj.le)))⟩

private lemma strictMatrix_injective {n k : ℕ} :
    Function.Injective (@strictMatrix n k) := by
  intro h g heq
  apply Subtype.ext
  funext j
  apply prefix_injective
  funext i
  exact congrFun (congrFun (congrArg Subtype.val heq) i) j

private lemma weakMatrix_injective {n k : ℕ} :
    Function.Injective (@weakMatrix n k) := by
  intro h g heq
  apply Subtype.ext
  funext j
  apply prefix_injective
  funext i
  have hh := congrFun (congrFun (congrArg Subtype.val heq) i) j
  change (!prefixCol (h.1 j) i) = (!prefixCol (g.1 j) i) at hh
  simpa using congrArg Bool.not hh

private lemma strictMatrix_surjective {n k : ℕ} :
    Function.Surjective (@strictMatrix n k) := by
  classical
  intro M
  have ha := columns_antitone M.1 M.2.1 (fun j j' hj => (M.2.2 j j' hj).le)
  have hp : ∀ j, ∃ h : Fin (n+1), (fun i => M.1 i j) = prefixCol h :=
    fun j => exists_prefix _ (ha j)
  let h : Fin k → Fin (n+1) := fun j => Classical.choose (hp j)
  have hh (j : Fin k) : (fun i => M.1 i j) = prefixCol (h j) :=
    Classical.choose_spec (hp j)
  have hstrict : StrictMono h := by
    intro j j' hj
    apply prefix_lex_lt.mp
    rw [← hh j, ← hh j']
    exact M.2.2 j j' hj
  refine ⟨⟨h, hstrict⟩, ?_⟩
  apply Subtype.ext
  funext i j
  exact (congrFun (hh j) i).symm

private lemma weakMatrix_surjective {n k : ℕ} :
    Function.Surjective (@weakMatrix n k) := by
  classical
  intro M
  let N : Fin n → Fin k → Bool := fun i j => !M.1 i j
  have hr : ∀ i i', i < i' → toLex (N i') ≤ toLex (N i) :=
    fun i i' hii => lex_not_le _ _ (M.2.1 i i' hii)
  have hc : ∀ j j', j < j' →
      toLex (fun i => N i j) ≤ toLex (fun i => N i j') :=
    fun j j' hj => lex_not_le _ _ (M.2.2 j j' hj)
  have ha := columns_antitone N hr hc
  have hp : ∀ j, ∃ h : Fin (n+1), (fun i => N i j) = prefixCol h :=
    fun j => exists_prefix _ (ha j)
  let h : Fin k → Fin (n+1) := fun j => Classical.choose (hp j)
  have hh (j : Fin k) : (fun i => N i j) = prefixCol (h j) :=
    Classical.choose_spec (hp j)
  have hmono : Monotone h := by
    intro j j' hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · apply prefix_lex_le.mp
      rw [← hh j, ← hh j']
      exact hc j j' hj
    · exact le_rfl
  refine ⟨⟨h, hmono⟩, ?_⟩
  apply Subtype.ext
  funext i j
  have hij := congrArg Bool.not (congrFun (hh j) i)
  change (!!M.1 i j) = (!prefixCol (h j) i) at hij
  simpa [weakMatrix, prefixMatrix] using hij.symm

theorem T_card (n k : ℕ) :
    OMA.S_oeis_a180987.T n k = Nat.card (StrictHeights n k) := by
  change Nat.card (StrictMatrices n k) = _
  exact (Nat.card_congr (Equiv.ofBijective (@strictMatrix n k)
    ⟨strictMatrix_injective, strictMatrix_surjective⟩)).symm

theorem A_card (n k : ℕ) :
    OMA.S_oeis_a180987.A180986 n k = Nat.card (Heights n k) := by
  change Nat.card (WeakMatrices n k) = _
  exact (Nat.card_congr (Equiv.ofBijective (@weakMatrix n k)
    ⟨weakMatrix_injective, weakMatrix_surjective⟩)).symm

end A180987Proof

namespace A180987Proof

theorem strict_gap {n k : ℕ} (f : Fin k → Fin (n + 1)) (hf : StrictMono f) :
    ∀ (a b : ℕ) (ha : a < k) (hb : b < k), a ≤ b →
      (f ⟨a, ha⟩).val + b ≤ (f ⟨b, hb⟩).val + a := by
  intro a b
  induction b with
  | zero =>
      intro ha hb hab
      have : a = 0 := by omega
      subst a
      simp
  | succ b ih =>
      intro ha hb hab
      by_cases he : a = b + 1
      · subst a
        simp
      · have hab' : a ≤ b := by omega
        have hb' : b < k := by omega
        have hp := ih ha hb' hab'
        have hs : (f ⟨b, hb'⟩).val < (f ⟨b+1, hb⟩).val := by
          exact hf (show (⟨b, hb'⟩ : Fin k) < ⟨b+1, hb⟩ from Nat.lt_succ_self b)
        omega

theorem index_le_height {n k : ℕ} (h : StrictHeights n k) (i : Fin k) :
    i.val ≤ (h.val i).val := by
  have hi := i.isLt
  have hz : 0 < k := by omega
  have hg := strict_gap h.val h.property 0 i.val hz i.isLt (Nat.zero_le _)
  simp only [Fin.eta, Nat.add_zero] at hg
  omega

theorem shifted_height_bound {n k : ℕ} (h : StrictHeights n k) (i : Fin k) :
    (h.val i).val - i.val < n - k + 1 + 1 := by
  have hi' := i.isLt
  have hk : 0 < k := by omega
  have hl : k - 1 < k := by omega
  have hi : i.val ≤ k - 1 := by omega
  have hg := strict_gap h.val h.property i.val (k-1) i.isLt hl hi
  simp only [Fin.eta] at hg
  have hb := (h.val ⟨k-1, hl⟩).isLt
  have hlow := index_le_height h i
  omega

def lowerHeights {n k : ℕ} (h : StrictHeights n k) : Heights (n-k+1) k :=
  ⟨fun i => ⟨(h.val i).val - i.val, shifted_height_bound h i⟩, by
    intro i j hij
    change (h.val i).val - i.val ≤ (h.val j).val - j.val
    have hg := strict_gap h.val h.property i.val j.val i.isLt j.isLt hij
    simp only [Fin.eta] at hg
    have hi := index_le_height h i
    have hj := index_le_height h j
    omega⟩

def raiseHeights {n k : ℕ} (hkn : k ≤ n) (h : Heights (n-k+1) k) :
    StrictHeights n k :=
  ⟨fun i => ⟨(h.val i).val + i.val, by
    have hh := (h.val i).isLt
    have hi := i.isLt
    omega⟩, by
    intro i j hij
    change (h.val i).val + i.val < (h.val j).val + j.val
    have hg : (h.val i).val ≤ (h.val j).val := h.property (le_of_lt hij)
    have hij' : i.val < j.val := hij
    omega⟩

def heightShiftEquiv (n k : ℕ) (hkn : k ≤ n) :
    StrictHeights n k ≃ Heights (n-k+1) k where
  toFun := lowerHeights
  invFun := raiseHeights hkn
  left_inv h := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (h.val i).val - i.val + i.val = (h.val i).val
    exact Nat.sub_add_cancel (index_le_height h i)
  right_inv h := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (h.val i).val + i.val - i.val = (h.val i).val
    omega

end A180987Proof

namespace A180987Proof

theorem solution : type_of% @OMA.S_oeis_a180987.main := by
  intro n k hk hkn
  rw [T_card, A_card]
  exact Nat.card_congr (heightShiftEquiv n k hkn)

end A180987Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a180987.main := A180987Proof.solution
