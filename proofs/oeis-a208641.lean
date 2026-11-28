import OMAStatements.S_oeis_a208641
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

-- Problem: A208641, Barker width-six array count and generating function.
-- Source: https://oeis.org/A208641
-- Statement credit: @marcusbuffett.
-- The generic triple-column counting framework and semantic bridge are adapted
-- from Genbox, A208639 proof PR33277, commit
-- 7a13fbb37f4ae5f16391cd2c2f2705676e737cb5.
-- Its width-four certificate does not cover this width-six target.
-- The width-six transfer certificate and algebra below were constructed independently.
-- The 4160 concrete states reduce to 45 classes with 310 live transitions.
-- Every base value and local transition is certified by ordinary kernel reduction.
-- Pending statement PR 35602, commit 435dbe83514e41df15bf55fe90aef6465ef17012.

-- Component: A208641Defs

/-!
The generic triple-column word-counting framework and the neighbor/cardinality bridge are
adapted from Genbox's complete proof of the width-four sibling A208639, commit
7a13fbb37f4ae5f16391cd2c2f2705676e737cb5:
https://github.com/Genbox/open-math-agents/blob/7a13fbb37f4ae5f16391cd2c2f2705676e737cb5/proofs/oeis-a208639.lean
The width-six transfer certificate and its resulting formula are established separately.
-/
namespace OMA.S_oeis_a208641
open Finset

section generic
variable {α : Type} [Fintype α] [DecidableEq α] (T : Option α → α → Option α → Bool)

def Lc {n : ℕ} (p : Option α) (x : Fin (n+1) → α) : Fin (n+1) → Option α :=
  Fin.cons (α := fun _ => Option α) p (fun k : Fin n => some (x k.castSucc))
def Rc {n : ℕ} (x : Fin (n+1) → α) : Fin (n+1) → Option α :=
  Fin.snoc (α := fun _ => Option α) (fun k : Fin n => some (x k.succ)) none
def Gd {n : ℕ} (p : Option α) (x : Fin (n+1) → α) : Prop := ∀ j, T (Lc p x j) (x j) (Rc x j) = true

def W : ℕ → Option α → α → ℕ
  | 0, p, c => if T p c none = true then 1 else 0
  | n + 1, p, c => ∑ d, if T p c (some d) = true then W (n) (some c) d else 0

end generic

abbrev Col := Fin 6 → Fin 2
def cget (c : Col) (r : ℕ) : Option (Fin 2) := if h : r < 6 then some (c ⟨r, h⟩) else none
def cntL (p : Option Col) (c : Col) (i : Fin 6) : ℕ :=
  match p with | none => 0 | some q => if q i = c i then 1 else 0
def cntU (c : Col) (i : Fin 6) : ℕ := if 1 ≤ i.val ∧ cget c (i.val - 1) = some (c i) then 1 else 0
def cntR (d : Option Col) (c : Col) (i : Fin 6) : ℕ :=
  match d with | none => 0 | some e => if 1 ≤ i.val ∧ cget e (i.val - 1) = some (c i) then 1 else 0
def TT (p : Option Col) (c : Col) (d : Option Col) : Bool :=
  decide (∀ i, cntL p c i + cntU c i + cntR d c i ≤ 1)

def S (m : ℕ) : ℕ := ∑ c : Col, if c 0 = 0 then W TT m none c else 0

end OMA.S_oeis_a208641

-- Component: A208641Semantic

/-!
The generic triple-column word-counting framework and the neighbor/cardinality bridge are
adapted from Genbox's complete proof of the width-four sibling A208639, commit
7a13fbb37f4ae5f16391cd2c2f2705676e737cb5:
https://github.com/Genbox/open-math-agents/blob/7a13fbb37f4ae5f16391cd2c2f2705676e737cb5/proofs/oeis-a208639.lean
The width-six transfer certificate and its resulting formula are established separately.
-/
namespace OMA.S_oeis_a208641
open Finset

section generic
variable {α : Type} [Fintype α] [DecidableEq α] (T : Option α → α → Option α → Bool)

theorem gd_cons {n : ℕ} (p : Option α) (c : α) (y : Fin (n+1) → α) :
    Gd T p (Fin.cons (α := fun _ => α) c y : Fin (n+2) → α) ↔ T p c (some (y 0)) = true ∧ Gd T (some c) y := by
  unfold Gd
  rw [Fin.forall_fin_succ]
  apply and_congr
  · have h1 : Lc p (Fin.cons (α := fun _ => α) c y : Fin (n+2) → α) 0 = p := by simp [Lc]
    have h2 : Rc (Fin.cons (α := fun _ => α) c y : Fin (n+2) → α) 0 = some (y 0) := by
      have : (0 : Fin (n+2)) = Fin.castSucc (0 : Fin (n+1)) := rfl
      rw [this]; simp [Rc]
    rw [h1, h2]; simp
  · apply forall_congr'
    intro j
    have h1 : Lc p (Fin.cons (α := fun _ => α) c y : Fin (n+2) → α) j.succ = Lc (some c) y j := by
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [Lc]
      · simp [Lc]
    have h2 : Rc (Fin.cons (α := fun _ => α) c y : Fin (n+2) → α) j.succ = Rc y j := by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [Rc]
      · simp [Rc]; rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [h1, h2]; simp

theorem gd_zero (p : Option α) (x : Fin 1 → α) : Gd T p x ↔ T p (x 0) none = true := by
  unfold Gd
  rw [Fin.forall_fin_one]
  have h1 : Lc p x 0 = p := by simp [Lc]
  have h2 : Rc x 0 = none := by
    show Fin.snoc (α := fun _ => Option α) _ none (Fin.last 0) = none
    exact Fin.snoc_last _ _
  rw [h1, h2]

open Classical in
theorem cardW (n : ℕ) : ∀ (p : Option α) (c : α),
    (Finset.univ.filter (fun x : Fin (n+1) → α => x 0 = c ∧ Gd T p x)).card = W T n p c := by
  induction n with
  | zero =>
    intro p c
    simp only [W]
    by_cases h : T p c none = true
    · rw [if_pos h, Finset.card_eq_one]
      refine ⟨fun _ => c, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, gd_zero]
      constructor
      · rintro ⟨h0, -⟩
        funext i
        rw [Fin.fin_one_eq_zero i]; exact h0
      · rintro rfl
        exact ⟨rfl, h⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      apply h
      rw [← hx.1]
      exact (gd_zero T p x).1 hx.2
  | succ n ih =>
    intro p c
    have e : (Finset.univ.filter (fun x : Fin (n+2) → α => x 0 = c ∧ Gd T p x)).card =
        (Finset.univ.filter (fun y : Fin (n+1) → α => T p c (some (y 0)) = true ∧ Gd T (some c) y)).card := by
      apply Finset.card_bij (fun x _ => Fin.tail x)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨h0, hg⟩ := hx
        have : x = Fin.cons c (Fin.tail x) := by rw [← h0]; exact (Fin.cons_self_tail x).symm
        rw [this, gd_cons] at hg
        exact hg
      · intro x hx x' hx' h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', hx.1, hx'.1, h]
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨Fin.cons c y, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp, (gd_cons T p c y).2 hy⟩
    rw [e, Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (n+1) → α => y 0) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [W]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : T p c (some d) = true
    · rw [if_pos h, ← ih (some c) d]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by rw [h1]; exact h, h2⟩, h1⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hyP hy0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyP
      apply h
      rw [← hy0]
      exact hyP.1
theorem rec_gen (K s : ℕ) (cf : ℕ → ℤ)
    (h0 : ∀ p c, ∑ j ∈ Finset.range (K+1), cf j * (W T (s + j) p c : ℤ) = 0) :
    ∀ n p c, ∑ j ∈ Finset.range (K+1), cf j * (W T (s + n + j) p c : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro p c
    have : ∀ j, (W T (s + (n+1) + j) p c : ℤ) =
        ∑ d, if T p c (some d) = true then (W T (s + n + j) (some c) d : ℤ) else 0 := by
      intro j
      rw [show s + (n+1) + j = (s+n+j) + 1 by omega]
      simp [W]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d _
    by_cases h : T p c (some d) = true
    · have := ih (some c) d
      simp only [h, if_true]
      simpa [← Finset.mul_sum] using this
    · simp [h]
end generic
theorem cget_eq (c : Col) (r : ℕ) (h : r < 6) : cget c r = some (c ⟨r, h⟩) := by
  simp [cget, h]

theorem lemU {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2) (j : Fin (m+1)) (i : Fin 6) :
    cntU (fun i => x i j) i =
      (if h : 1 ≤ i.val then (if x ⟨i.val - 1, by omega⟩ j = x i j then 1 else 0) else 0) := by
  unfold cntU
  by_cases h : 1 ≤ i.val
  · rw [dif_pos h, cget_eq _ _ (by omega)]
    simp [h]
  · rw [dif_neg h]; simp [h]

theorem lemL {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2) (j : Fin (m+1)) (i : Fin 6) :
    cntL (Lc none (fun j i => x i j) j) (fun i => x i j) i =
      (if h : 1 ≤ j.val then (if x i ⟨j.val - 1, by omega⟩ = x i j then 1 else 0) else 0) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [cntL, Lc]
  · have e : (⟨(k.succ : Fin (m+1)).val - 1, by omega⟩ : Fin (m+1)) = k.castSucc := Fin.ext (by simp)
    have h1 : 1 ≤ (k.succ : Fin (m+1)).val := by simp
    simp only [Lc, Fin.cons_succ, cntL, dif_pos h1, e]

theorem lemR {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2) (j : Fin (m+1)) (i : Fin 6) :
    cntR (Rc (fun j i => x i j) j) (fun i => x i j) i =
      (if h : 1 ≤ i.val ∧ j.val + 1 < m + 1 then
        (if x ⟨i.val - 1, by omega⟩ ⟨j.val + 1, h.2⟩ = x i j then 1 else 0) else 0) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have : ¬ (1 ≤ i.val ∧ (Fin.last m).val + 1 < m + 1) := by simp
    rw [dif_neg this]
    simp [cntR, Rc]
  · have h2 : (k.castSucc : Fin (m+1)).val + 1 < m + 1 := by simp
    have e : (⟨(k.castSucc : Fin (m+1)).val + 1, h2⟩ : Fin (m+1)) = k.succ := Fin.ext (by simp)
    simp only [Rc, Fin.snoc_castSucc, cntR]
    by_cases h : 1 ≤ i.val
    · rw [dif_pos ⟨h, h2⟩, cget_eq _ _ (by omega)]
      simp only [e, h, true_and]
      simp
    · rw [dif_neg (fun hh => h hh.1)]
      simp [h]

open Classical in
theorem left_count {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2)
    (i : Fin 6) (j : Fin (m+1)) :
    cntL (Lc none (fun j i => x i j) j) (fun i => x i j) i =
      if eqLeft x i j then 1 else 0 := by
  rw [lemL]
  by_cases h : 1 ≤ j.val
  · have he : eqLeft x i j ↔ x i ⟨j.val - 1, by omega⟩ = x i j := by
      constructor
      · rintro ⟨j', hj', hx⟩
        have e : j' = ⟨j.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        simpa only [e] using hx
      · intro hx
        exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, hx⟩
    simp only [dif_pos h, he]
  · have he : ¬ eqLeft x i j := by rintro ⟨j', hj', _⟩; omega
    simp only [dif_neg h, if_neg he]

open Classical in
theorem up_count {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2)
    (i : Fin 6) (j : Fin (m+1)) :
    cntU (fun i => x i j) i = if eqUp x i j then 1 else 0 := by
  rw [lemU]
  by_cases h : 1 ≤ i.val
  · have he : eqUp x i j ↔ x ⟨i.val - 1, by omega⟩ j = x i j := by
      constructor
      · rintro ⟨i', hi', hx⟩
        have e : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        simpa only [e] using hx
      · intro hx
        exact ⟨⟨i.val - 1, by omega⟩, by simp; omega, hx⟩
    simp only [dif_pos h, he]
  · have he : ¬ eqUp x i j := by rintro ⟨i', hi', _⟩; omega
    simp only [dif_neg h, if_neg he]

open Classical in
theorem right_count {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2)
    (i : Fin 6) (j : Fin (m+1)) :
    cntR (Rc (fun j i => x i j) j) (fun i => x i j) i =
      if eqRightUp x i j then 1 else 0 := by
  rw [lemR]
  by_cases h : 1 ≤ i.val ∧ j.val + 1 < m + 1
  · have he : eqRightUp x i j ↔
        x ⟨i.val - 1, by omega⟩ ⟨j.val + 1, h.2⟩ = x i j := by
      constructor
      · rintro ⟨i', j', hi', hj', hx⟩
        have ei : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        have ej : j' = ⟨j.val + 1, h.2⟩ := Fin.ext hj'
        simpa only [ei, ej] using hx
      · intro hx
        exact ⟨⟨i.val - 1, by omega⟩, ⟨j.val + 1, h.2⟩, by simp; omega, rfl, hx⟩
    simp only [dif_pos h, he]
  · have he : ¬ eqRightUp x i j := by
      rintro ⟨i', j', hi', hj', _⟩
      have := j'.isLt
      omega
    simp only [dif_neg h, if_neg he]

theorem three_indicators (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    ((if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) : ℕ) ≤ 1 ↔
      ¬ (P ∧ Q) ∧ ¬ (P ∧ R) ∧ ¬ (Q ∧ R) := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp [hp, hq, hr]

theorem fewEqual_iff {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2) :
    fewEqual x ↔ Gd TT none (fun j i => x i j) := by
  classical
  unfold fewEqual Gd TT
  simp only [decide_eq_true_eq]
  constructor
  · intro h j i
    rw [left_count, up_count, right_count, three_indicators]
    exact h i j
  · intro h i j
    have hh := h j i
    rw [left_count, up_count, right_count, three_indicators] at hh
    exact hh

theorem newInOrder_iff {m : ℕ} (x : Fin 6 → Fin (m+1) → Fin 2) :
    newInOrder x ↔ x 0 0 = 0 := by
  constructor
  · intro h
    by_contra hne
    have hx : x 0 0 = 1 := by omega
    obtain ⟨i', j', hpre, _⟩ := h 0 0 hx
    rcases hpre with hpre | ⟨_, hpre⟩ <;> simp at hpre
  · intro h i j hx
    refine ⟨0, 0, ?_, h⟩
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj; rw [h] at hx; exact absurd hx (by simp)
      · exact Or.inr ⟨hi.symm, (Fin.pos_iff_ne_zero.mpr hj)⟩
    · exact Or.inl (Fin.pos_iff_ne_zero.mpr hi)

open Classical in
theorem a_eq (m : ℕ) : a (m + 1) = S m := by
  unfold a S
  have e : ((Finset.univ : Finset (Fin 6 → Fin (m+1) → Fin 2)).filter
      (fun x => newInOrder x ∧ fewEqual x)).card =
      ((Finset.univ : Finset (Fin (m+1) → Col)).filter
        (fun y => Gd TT none y ∧ y 0 0 = 0)).card := by
    apply Finset.card_equiv (Equiv.piComm (fun (_ : Fin 6) (_ : Fin (m+1)) => Fin 2))
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.piComm_apply]
    rw [newInOrder_iff, fewEqual_iff]
    exact and_comm
  rw [e, Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (m+1) → Col => y 0)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c 0 = 0
  · rw [if_pos h, ← cardW TT m none c]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by rw [h1]; exact h⟩, h1⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hyP hy0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyP
    apply h
    rw [← hy0]
    exact hyP.2

theorem rec_S (n : ℕ) (cf : ℕ → ℤ)
    (h0 : ∀ p c, ∑ j ∈ Finset.range 7, cf j * (W TT (3 + j) p c : ℤ) = 0) :
    ∑ j ∈ Finset.range 7, cf j * (S (3 + n + j) : ℤ) = 0 := by
  have h := rec_gen TT 6 3 cf h0 n none
  have e : ∀ m, (S m : ℤ) = ∑ c : Col, if c 0 = 0 then (W TT m none c : ℤ) else 0 := by
    intro m; unfold S; push_cast; apply Finset.sum_congr rfl; intro c _; split_ifs <;> simp
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : c 0 = 0
  · simp only [hc, if_true]
    simpa [← Finset.mul_sum] using h c
  · simp [hc]

end OMA.S_oeis_a208641

-- Component: A208641RecurrenceCore

namespace A208641RecurrenceCore

theorem recurrence (a S : ℕ → ℕ)
    (a_eq : ∀ m : ℕ, a (m + 1) = S m) (n : ℕ)
    (h : ∑ j ∈ Finset.range 7,
      ([(2 : ℤ), -11, 25, -30, 20, -7, 1].getD j 0) * (S (3+n+j) : ℤ) = 0) : (a (n + 10) : ℚ) =
    7 * a (n + 9) - 20 * a (n + 8) + 30 * a (n + 7) - 25 * a (n + 6) +
      11 * a (n + 5) - 2 * a (n + 4) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_cons_zero, List.getD_cons_succ, zero_add, Nat.add_zero] at h
  have e1 : a (n + 10) = S (3 + n + 6) := by
    rw [show n + 10 = (3 + n + 6) + 1 by omega]; exact a_eq _
  have e2 : a (n + 9) = S (3 + n + 5) := by
    rw [show n + 9 = (3 + n + 5) + 1 by omega]; exact a_eq _
  have e3 : a (n + 8) = S (3 + n + 4) := by
    rw [show n + 8 = (3 + n + 4) + 1 by omega]; exact a_eq _
  have e4 : a (n + 7) = S (3 + n + 3) := by
    rw [show n + 7 = (3 + n + 3) + 1 by omega]; exact a_eq _
  have e5 : a (n + 6) = S (3 + n + 2) := by
    rw [show n + 6 = (3 + n + 2) + 1 by omega]; exact a_eq _
  have e6 : a (n + 5) = S (3 + n + 1) := by
    rw [show n + 5 = (3 + n + 1) + 1 by omega]; exact a_eq _
  have e7 : a (n + 4) = S (3 + n) := by
    rw [show n + 4 = (3 + n) + 1 by omega]; exact a_eq _
  rw [e1, e2, e3, e4, e5, e6, e7]
  have hz : (S (3 + n + 6) : ℤ) =
      7 * S (3 + n + 5) - 20 * S (3 + n + 4) + 30 * S (3 + n + 3) -
        25 * S (3 + n + 2) + 11 * S (3 + n + 1) - 2 * S (3 + n) := by
    linarith
  exact_mod_cast hz


end A208641RecurrenceCore

-- Component: A208641Quotient

namespace OMA.S_oeis_a208641
open Finset

/-- Bit coding of one six-entry column. -/
def colCode (c : Col) : ℕ := (c 0).val+2*(c 1).val+4*(c 2).val+8*(c 3).val+16*(c 4).val+32*(c 5).val
def pairCode (p : Option Col) (c : Col) : ℕ := 64*(match p with | none => 64 | some p => colCode p)+colCode c
/-- Compression table for the finite transfer states; correctness is checked separately. -/
def classIndex (k : ℕ) : Fin 45 := (if k < 2080 then (if k < 1040 then (if k < 520 then (if k < 260 then (if k < 130 then (if k < 65 then (if k < 32 then (if k < 16 then 0 else (if k < 24 then (if k < 20 then 0 else (if k < 22 then (if k < 21 then 0 else 1) else (if k < 23 then 2 else 1))) else (if k < 28 then (if k < 26 then 0 else 2) else (if k < 30 then (if k < 29 then 0 else 3) else (if k < 31 then 4 else 1))))) else (if k < 48 then (if k < 40 then 0 else (if k < 44 then (if k < 42 then 0 else 5) else (if k < 46 then (if k < 45 then 0 else 6) else (if k < 47 then 7 else 5)))) else (if k < 56 then (if k < 52 then 0 else (if k < 54 then (if k < 53 then 0 else 8) else (if k < 55 then 9 else 8))) else (if k < 60 then (if k < 58 then 0 else 10) else (if k < 62 then (if k < 61 then 0 else 11) else (if k < 63 then 12 else (if k < 64 then 1 else 0))))))) else (if k < 97 then (if k < 81 then 0 else (if k < 89 then (if k < 85 then 0 else (if k < 87 then (if k < 86 then 1 else 2) else (if k < 88 then 1 else 0))) else (if k < 93 then (if k < 91 then (if k < 90 then 0 else 2) else (if k < 92 then 2 else 0)) else (if k < 95 then (if k < 94 then 3 else 4) else (if k < 96 then 1 else 0))))) else (if k < 113 then (if k < 105 then 0 else (if k < 109 then (if k < 107 then (if k < 106 then 0 else 5) else (if k < 108 then 5 else 0)) else (if k < 111 then (if k < 110 then 6 else 7) else (if k < 112 then 5 else 0)))) else (if k < 121 then (if k < 117 then 0 else (if k < 119 then (if k < 118 then 8 else 9) else (if k < 120 then 8 else 0))) else (if k < 125 then (if k < 123 then (if k < 122 then 0 else 10) else (if k < 124 then 10 else 0)) else (if k < 127 then (if k < 126 then 11 else 12) else (if k < 128 then 1 else 0))))))) else (if k < 195 then (if k < 162 then (if k < 146 then 0 else (if k < 154 then (if k < 150 then (if k < 148 then 0 else 1) else (if k < 152 then (if k < 151 then 1 else 0) else 0)) else (if k < 158 then (if k < 156 then (if k < 155 then 2 else 0) else (if k < 157 then 3 else 13)) else (if k < 160 then (if k < 159 then 1 else 0) else 0)))) else (if k < 178 then (if k < 170 then 0 else (if k < 174 then (if k < 172 then (if k < 171 then 5 else 0) else (if k < 173 then 6 else 14)) else (if k < 176 then (if k < 175 then 5 else 0) else 0))) else (if k < 186 then (if k < 182 then (if k < 180 then 0 else 8) else (if k < 184 then (if k < 183 then 8 else 0) else 0)) else (if k < 190 then (if k < 188 then (if k < 187 then 10 else 0) else (if k < 189 then 11 else 15)) else (if k < 192 then (if k < 191 then 1 else 0) else 0))))) else (if k < 227 then (if k < 211 then 0 else (if k < 219 then (if k < 215 then (if k < 213 then (if k < 212 then 0 else 1) else 1) else (if k < 217 then 0 else (if k < 218 then 0 else 2))) else (if k < 223 then (if k < 221 then (if k < 220 then 0 else 3) else (if k < 222 then 13 else 1)) else 0))) else (if k < 243 then (if k < 235 then (if k < 231 then 0 else (if k < 233 then 0 else (if k < 234 then 0 else 5))) else (if k < 239 then (if k < 237 then (if k < 236 then 0 else 6) else (if k < 238 then 14 else 5)) else 0)) else (if k < 251 then (if k < 247 then (if k < 245 then (if k < 244 then 0 else 8) else 8) else (if k < 249 then 0 else (if k < 250 then 0 else 10))) else (if k < 255 then (if k < 253 then (if k < 252 then 0 else 11) else (if k < 254 then 15 else 1)) else 0)))))) else (if k < 390 then (if k < 325 then (if k < 292 then (if k < 276 then 0 else (if k < 284 then (if k < 280 then (if k < 278 then (if k < 277 then 0 else 1) else 0) else (if k < 282 then (if k < 281 then 0 else 2) else (if k < 283 then 16 else 17))) else (if k < 288 then (if k < 286 then (if k < 285 then 0 else 1) else 0) else 0))) else (if k < 308 then (if k < 300 then (if k < 296 then 0 else (if k < 298 then (if k < 297 then 0 else 5) else 5)) else (if k < 304 then (if k < 302 then (if k < 301 then 0 else 5) else 0) else 0)) else (if k < 316 then (if k < 312 then (if k < 310 then (if k < 309 then 0 else 8) else 0) else (if k < 314 then (if k < 313 then 0 else 10) else (if k < 315 then 18 else 19))) else (if k < 320 then (if k < 318 then (if k < 317 then 0 else 1) else 0) else 0)))) else (if k < 357 then (if k < 341 then 0 else (if k < 349 then (if k < 345 then (if k < 343 then (if k < 342 then 1 else 0) else 0) else (if k < 347 then (if k < 346 then 2 else 16) else (if k < 348 then 17 else 0))) else (if k < 353 then (if k < 351 then (if k < 350 then 1 else 0) else 0) else 0))) else (if k < 373 then (if k < 365 then (if k < 361 then 0 else (if k < 363 then 5 else (if k < 364 then 5 else 0))) else (if k < 369 then (if k < 367 then (if k < 366 then 5 else 0) else 0) else 0)) else (if k < 381 then (if k < 377 then (if k < 375 then (if k < 374 then 8 else 0) else 0) else (if k < 379 then (if k < 378 then 10 else 18) else (if k < 380 then 19 else 0))) else (if k < 385 then (if k < 383 then (if k < 382 then 1 else 0) else 0) else 0))))) else (if k < 455 then (if k < 422 then (if k < 406 then (if k < 398 then 0 else (if k < 402 then 0 else (if k < 404 then 0 else 1))) else (if k < 414 then (if k < 410 then (if k < 408 then 0 else (if k < 409 then 2 else 20)) else (if k < 412 then (if k < 411 then 17 else 0) else 1)) else 0)) else (if k < 438 then (if k < 430 then (if k < 426 then (if k < 424 then 0 else (if k < 425 then 5 else 6)) else (if k < 428 then (if k < 427 then 5 else 0) else 5)) else (if k < 434 then 0 else (if k < 436 then 0 else 8))) else (if k < 446 then (if k < 442 then (if k < 440 then 0 else (if k < 441 then 10 else 21)) else (if k < 444 then (if k < 443 then 19 else 0) else 1)) else 0))) else (if k < 487 then (if k < 471 then (if k < 463 then 0 else (if k < 467 then 0 else (if k < 469 then (if k < 468 then 0 else 1) else (if k < 470 then 1 else 0)))) else (if k < 479 then (if k < 475 then (if k < 473 then (if k < 472 then 0 else 2) else (if k < 474 then 20 else 17)) else (if k < 477 then (if k < 476 then 0 else 1) else (if k < 478 then 1 else 0))) else 0)) else (if k < 503 then (if k < 495 then (if k < 491 then (if k < 489 then (if k < 488 then 0 else 5) else (if k < 490 then 6 else 5)) else (if k < 493 then (if k < 492 then 0 else 5) else (if k < 494 then 5 else 0))) else (if k < 499 then 0 else (if k < 501 then (if k < 500 then 0 else 8) else (if k < 502 then 8 else 0)))) else (if k < 511 then (if k < 507 then (if k < 505 then (if k < 504 then 0 else 10) else (if k < 506 then 21 else 19)) else (if k < 509 then (if k < 508 then 0 else 1) else (if k < 510 then 1 else 0))) else 0)))))) else (if k < 780 then (if k < 650 then (if k < 585 then (if k < 552 then (if k < 536 then (if k < 528 then 0 else (if k < 532 then (if k < 530 then 0 else 1) else (if k < 534 then (if k < 533 then 0 else 1) else (if k < 535 then 2 else 1)))) else (if k < 544 then (if k < 540 then (if k < 538 then 0 else 1) else 0) else 0)) else (if k < 568 then (if k < 560 then (if k < 556 then (if k < 554 then 0 else 5) else 0) else (if k < 564 then (if k < 562 then 0 else 8) else (if k < 566 then (if k < 565 then 0 else 22) else (if k < 567 then 23 else 24)))) else (if k < 576 then (if k < 572 then (if k < 570 then 0 else 1) else 0) else 0))) else (if k < 617 then (if k < 601 then (if k < 593 then 0 else (if k < 597 then (if k < 595 then (if k < 594 then 0 else 1) else (if k < 596 then 1 else 0)) else (if k < 599 then (if k < 598 then 1 else 2) else (if k < 600 then 1 else 0)))) else (if k < 609 then (if k < 605 then (if k < 603 then (if k < 602 then 0 else 1) else (if k < 604 then 1 else 0)) else 0) else 0)) else (if k < 633 then (if k < 625 then (if k < 621 then (if k < 619 then (if k < 618 then 0 else 5) else (if k < 620 then 5 else 0)) else 0) else (if k < 629 then (if k < 627 then (if k < 626 then 0 else 8) else (if k < 628 then 8 else 0)) else (if k < 631 then (if k < 630 then 22 else 23) else (if k < 632 then 24 else 0)))) else (if k < 641 then (if k < 637 then (if k < 635 then (if k < 634 then 0 else 1) else (if k < 636 then 1 else 0)) else 0) else 0)))) else (if k < 715 then (if k < 682 then (if k < 666 then (if k < 658 then 0 else (if k < 662 then (if k < 660 then (if k < 659 then 1 else 0) else 1) else (if k < 664 then (if k < 663 then 1 else 0) else 0))) else (if k < 674 then (if k < 670 then (if k < 668 then (if k < 667 then 1 else 0) else 0) else 0) else 0)) else (if k < 698 then (if k < 690 then (if k < 686 then (if k < 684 then (if k < 683 then 5 else 0) else 0) else 0) else (if k < 694 then (if k < 692 then (if k < 691 then 8 else 0) else (if k < 693 then 22 else 25)) else (if k < 696 then (if k < 695 then 24 else 0) else 0))) else (if k < 706 then (if k < 702 then (if k < 700 then (if k < 699 then 1 else 0) else 0) else 0) else 0))) else (if k < 747 then (if k < 731 then (if k < 723 then (if k < 719 then 0 else (if k < 721 then 0 else (if k < 722 then 0 else 1))) else (if k < 727 then (if k < 725 then (if k < 724 then 0 else 1) else 1) else (if k < 729 then 0 else (if k < 730 then 0 else 1)))) else (if k < 739 then 0 else (if k < 743 then 0 else (if k < 745 then 0 else (if k < 746 then 0 else 5))))) else (if k < 763 then (if k < 755 then (if k < 751 then 0 else (if k < 753 then 0 else (if k < 754 then 0 else 8))) else (if k < 759 then (if k < 757 then (if k < 756 then 0 else 22) else (if k < 758 then 25 else 24)) else (if k < 761 then 0 else (if k < 762 then 0 else 1)))) else 0)))) else (if k < 910 then (if k < 845 then (if k < 812 then (if k < 796 then (if k < 788 then (if k < 784 then 0 else (if k < 786 then (if k < 785 then 0 else 1) else (if k < 787 then 17 else 2))) else (if k < 792 then (if k < 790 then (if k < 789 then 0 else 1) else 0) else (if k < 794 then (if k < 793 then 0 else 1) else 1))) else (if k < 804 then 0 else (if k < 808 then 0 else (if k < 810 then (if k < 809 then 0 else 5) else 5)))) else (if k < 828 then (if k < 820 then (if k < 816 then 0 else (if k < 818 then (if k < 817 then 0 else 8) else (if k < 819 then 26 else 27))) else (if k < 824 then (if k < 822 then (if k < 821 then 0 else 24) else 0) else (if k < 826 then (if k < 825 then 0 else 1) else 1))) else 0)) else (if k < 877 then (if k < 861 then (if k < 853 then (if k < 849 then 0 else (if k < 851 then (if k < 850 then 1 else 17) else (if k < 852 then 2 else 0))) else (if k < 857 then (if k < 855 then (if k < 854 then 1 else 0) else 0) else (if k < 859 then 1 else (if k < 860 then 1 else 0)))) else (if k < 869 then 0 else (if k < 873 then 0 else (if k < 875 then 5 else (if k < 876 then 5 else 0))))) else (if k < 893 then (if k < 885 then (if k < 881 then 0 else (if k < 883 then (if k < 882 then 8 else 26) else (if k < 884 then 27 else 0))) else (if k < 889 then (if k < 887 then (if k < 886 then 24 else 0) else 0) else (if k < 891 then 1 else (if k < 892 then 1 else 0)))) else 0))) else (if k < 975 then (if k < 942 then (if k < 926 then (if k < 918 then (if k < 914 then (if k < 912 then 0 else (if k < 913 then 1 else 3)) else (if k < 916 then (if k < 915 then 2 else 0) else 1)) else (if k < 922 then (if k < 920 then 0 else (if k < 921 then 1 else 2)) else (if k < 924 then (if k < 923 then 1 else 0) else 0))) else (if k < 934 then 0 else (if k < 938 then (if k < 936 then 0 else (if k < 937 then 5 else 6)) else (if k < 940 then (if k < 939 then 5 else 0) else 0)))) else (if k < 958 then (if k < 950 then (if k < 946 then (if k < 944 then 0 else (if k < 945 then 8 else 28)) else (if k < 948 then (if k < 947 then 27 else 0) else 24)) else (if k < 954 then (if k < 952 then 0 else (if k < 953 then 1 else 2)) else (if k < 956 then (if k < 955 then 1 else 0) else 0))) else 0)) else (if k < 1007 then (if k < 991 then (if k < 983 then (if k < 979 then (if k < 977 then (if k < 976 then 0 else 1) else (if k < 978 then 3 else 2)) else (if k < 981 then (if k < 980 then 0 else 1) else (if k < 982 then 1 else 0))) else (if k < 987 then (if k < 985 then (if k < 984 then 0 else 1) else (if k < 986 then 2 else 1)) else 0)) else (if k < 999 then 0 else (if k < 1003 then (if k < 1001 then (if k < 1000 then 0 else 5) else (if k < 1002 then 6 else 5)) else 0))) else (if k < 1023 then (if k < 1015 then (if k < 1011 then (if k < 1009 then (if k < 1008 then 0 else 8) else (if k < 1010 then 28 else 27)) else (if k < 1013 then (if k < 1012 then 0 else 24) else (if k < 1014 then 24 else 0))) else (if k < 1019 then (if k < 1017 then (if k < 1016 then 0 else 1) else (if k < 1018 then 2 else 1)) else 0)) else 0)))))) else (if k < 1560 then (if k < 1300 then (if k < 1170 then (if k < 1105 then (if k < 1072 then (if k < 1056 then (if k < 1048 then (if k < 1044 then 0 else (if k < 1046 then (if k < 1045 then 0 else 1) else (if k < 1047 then 2 else 1))) else 0) else (if k < 1064 then (if k < 1060 then 0 else (if k < 1062 then (if k < 1061 then 0 else 5) else (if k < 1063 then 6 else 5))) else (if k < 1068 then (if k < 1066 then 0 else 29) else (if k < 1070 then (if k < 1069 then 0 else 30) else (if k < 1071 then 31 else 32))))) else (if k < 1088 then (if k < 1080 then (if k < 1076 then 0 else (if k < 1078 then (if k < 1077 then 0 else 1) else (if k < 1079 then 2 else 1))) else 0) else 0)) else (if k < 1137 then (if k < 1121 then (if k < 1113 then (if k < 1109 then 0 else (if k < 1111 then (if k < 1110 then 1 else 2) else (if k < 1112 then 1 else 0))) else 0) else (if k < 1129 then (if k < 1125 then 0 else (if k < 1127 then (if k < 1126 then 5 else 6) else (if k < 1128 then 5 else 0))) else (if k < 1133 then (if k < 1131 then (if k < 1130 then 0 else 29) else (if k < 1132 then 29 else 0)) else (if k < 1135 then (if k < 1134 then 30 else 31) else (if k < 1136 then 32 else 0))))) else (if k < 1153 then (if k < 1145 then (if k < 1141 then 0 else (if k < 1143 then (if k < 1142 then 1 else 2) else (if k < 1144 then 1 else 0))) else 0) else 0))) else (if k < 1235 then (if k < 1202 then (if k < 1186 then (if k < 1178 then (if k < 1174 then (if k < 1172 then 0 else 1) else (if k < 1176 then (if k < 1175 then 1 else 0) else 0)) else 0) else (if k < 1194 then (if k < 1190 then (if k < 1188 then 0 else 5) else (if k < 1192 then (if k < 1191 then 5 else 0) else 0)) else (if k < 1198 then (if k < 1196 then (if k < 1195 then 29 else 0) else (if k < 1197 then 30 else 33)) else (if k < 1200 then (if k < 1199 then 32 else 0) else 0)))) else (if k < 1218 then (if k < 1210 then (if k < 1206 then (if k < 1204 then 0 else 1) else (if k < 1208 then (if k < 1207 then 1 else 0) else 0)) else 0) else 0)) else (if k < 1267 then (if k < 1251 then (if k < 1243 then (if k < 1239 then (if k < 1237 then (if k < 1236 then 0 else 1) else 1) else 0) else 0) else (if k < 1259 then (if k < 1255 then (if k < 1253 then (if k < 1252 then 0 else 5) else 5) else (if k < 1257 then 0 else (if k < 1258 then 0 else 29))) else (if k < 1263 then (if k < 1261 then (if k < 1260 then 0 else 30) else (if k < 1262 then 33 else 32)) else 0))) else (if k < 1283 then (if k < 1275 then (if k < 1271 then (if k < 1269 then (if k < 1268 then 0 else 1) else 1) else 0) else 0) else 0)))) else (if k < 1430 then (if k < 1365 then (if k < 1332 then (if k < 1316 then (if k < 1308 then (if k < 1304 then (if k < 1302 then (if k < 1301 then 0 else 1) else 0) else 0) else 0) else (if k < 1324 then (if k < 1320 then (if k < 1318 then (if k < 1317 then 0 else 5) else 0) else (if k < 1322 then (if k < 1321 then 0 else 29) else (if k < 1323 then 34 else 35))) else (if k < 1328 then (if k < 1326 then (if k < 1325 then 0 else 32) else 0) else 0))) else (if k < 1348 then (if k < 1340 then (if k < 1336 then (if k < 1334 then (if k < 1333 then 0 else 1) else 0) else 0) else 0) else 0)) else (if k < 1397 then (if k < 1381 then (if k < 1373 then (if k < 1369 then (if k < 1367 then (if k < 1366 then 1 else 0) else 0) else 0) else 0) else (if k < 1389 then (if k < 1385 then (if k < 1383 then (if k < 1382 then 5 else 0) else 0) else (if k < 1387 then (if k < 1386 then 29 else 34) else (if k < 1388 then 35 else 0))) else (if k < 1393 then (if k < 1391 then (if k < 1390 then 32 else 0) else 0) else 0))) else (if k < 1413 then (if k < 1405 then (if k < 1401 then (if k < 1399 then (if k < 1398 then 1 else 0) else 0) else 0) else 0) else (if k < 1421 then 0 else (if k < 1425 then 0 else (if k < 1427 then 0 else (if k < 1428 then 0 else 1))))))) else (if k < 1495 then (if k < 1462 then (if k < 1446 then (if k < 1438 then 0 else (if k < 1442 then 0 else (if k < 1444 then 0 else 5))) else (if k < 1454 then (if k < 1450 then (if k < 1448 then 0 else (if k < 1449 then 29 else 36)) else (if k < 1452 then (if k < 1451 then 35 else 0) else 32)) else (if k < 1458 then 0 else (if k < 1460 then 0 else 1)))) else (if k < 1478 then 0 else (if k < 1486 then 0 else (if k < 1490 then 0 else (if k < 1492 then 0 else (if k < 1493 then 1 else (if k < 1494 then 1 else 0))))))) else (if k < 1527 then (if k < 1511 then (if k < 1503 then 0 else (if k < 1507 then 0 else (if k < 1509 then (if k < 1508 then 0 else 5) else (if k < 1510 then 5 else 0)))) else (if k < 1519 then (if k < 1515 then (if k < 1513 then (if k < 1512 then 0 else 29) else (if k < 1514 then 36 else 35)) else (if k < 1517 then (if k < 1516 then 0 else 32) else (if k < 1518 then 32 else 0))) else (if k < 1523 then 0 else (if k < 1525 then (if k < 1524 then 0 else 1) else (if k < 1526 then 1 else 0))))) else (if k < 1543 then 0 else (if k < 1551 then 0 else (if k < 1555 then (if k < 1553 then 0 else (if k < 1554 then 0 else 1)) else (if k < 1557 then (if k < 1556 then 1 else 0) else (if k < 1558 then 1 else (if k < 1559 then 2 else 1)))))))))) else (if k < 1820 then (if k < 1690 then (if k < 1625 then (if k < 1592 then (if k < 1576 then (if k < 1568 then 0 else (if k < 1572 then (if k < 1570 then 0 else 5) else (if k < 1574 then (if k < 1573 then 0 else 37) else (if k < 1575 then 38 else 39)))) else (if k < 1584 then (if k < 1580 then (if k < 1578 then 0 else 32) else 0) else (if k < 1588 then (if k < 1586 then 0 else 1) else (if k < 1590 then (if k < 1589 then 0 else 1) else (if k < 1591 then 2 else 1))))) else (if k < 1608 then 0 else (if k < 1616 then 0 else (if k < 1620 then (if k < 1618 then 0 else 1) else (if k < 1622 then (if k < 1621 then 0 else 1) else (if k < 1623 then 2 else (if k < 1624 then 1 else 0))))))) else (if k < 1657 then (if k < 1641 then (if k < 1633 then 0 else (if k < 1637 then (if k < 1635 then (if k < 1634 then 0 else 5) else (if k < 1636 then 5 else 0)) else (if k < 1639 then (if k < 1638 then 37 else 38) else (if k < 1640 then 39 else 0)))) else (if k < 1649 then (if k < 1645 then (if k < 1643 then (if k < 1642 then 0 else 32) else (if k < 1644 then 32 else 0)) else 0) else (if k < 1653 then (if k < 1651 then (if k < 1650 then 0 else 1) else (if k < 1652 then 1 else 0)) else (if k < 1655 then (if k < 1654 then 1 else 2) else (if k < 1656 then 1 else 0))))) else (if k < 1673 then 0 else (if k < 1681 then 0 else (if k < 1685 then (if k < 1683 then (if k < 1682 then 0 else 1) else (if k < 1684 then 0 else 1)) else (if k < 1687 then 1 else 0)))))) else (if k < 1755 then (if k < 1722 then (if k < 1706 then (if k < 1698 then 0 else (if k < 1702 then (if k < 1700 then (if k < 1699 then 5 else 0) else (if k < 1701 then 37 else 40)) else (if k < 1704 then (if k < 1703 then 39 else 0) else 0))) else (if k < 1714 then (if k < 1710 then (if k < 1708 then (if k < 1707 then 32 else 0) else 0) else 0) else (if k < 1718 then (if k < 1716 then (if k < 1715 then 1 else 0) else 1) else (if k < 1720 then (if k < 1719 then 1 else 0) else 0)))) else (if k < 1738 then 0 else (if k < 1746 then 0 else (if k < 1750 then (if k < 1748 then (if k < 1747 then 1 else 0) else 1) else (if k < 1752 then (if k < 1751 then 1 else 0) else 0))))) else (if k < 1787 then (if k < 1771 then (if k < 1763 then (if k < 1759 then 0 else (if k < 1761 then 0 else (if k < 1762 then 0 else 5))) else (if k < 1767 then (if k < 1765 then (if k < 1764 then 0 else 37) else (if k < 1766 then 40 else 39)) else (if k < 1769 then 0 else (if k < 1770 then 0 else 32)))) else (if k < 1779 then (if k < 1775 then 0 else (if k < 1777 then 0 else (if k < 1778 then 0 else 1))) else (if k < 1783 then (if k < 1781 then (if k < 1780 then 0 else 1) else 1) else 0))) else (if k < 1803 then 0 else (if k < 1811 then (if k < 1807 then 0 else (if k < 1809 then 0 else (if k < 1810 then 1 else 17))) else (if k < 1815 then (if k < 1813 then (if k < 1812 then 2 else 0) else (if k < 1814 then 1 else 0)) else 0)))))) else (if k < 1950 then (if k < 1885 then (if k < 1852 then (if k < 1836 then (if k < 1828 then (if k < 1824 then 0 else (if k < 1826 then (if k < 1825 then 0 else 5) else (if k < 1827 then 41 else 42))) else (if k < 1832 then (if k < 1830 then (if k < 1829 then 0 else 39) else 0) else (if k < 1834 then (if k < 1833 then 0 else 32) else 32))) else (if k < 1844 then (if k < 1840 then 0 else (if k < 1842 then (if k < 1841 then 0 else 1) else (if k < 1843 then 17 else 2))) else (if k < 1848 then (if k < 1846 then (if k < 1845 then 0 else 1) else 0) else 0))) else (if k < 1868 then 0 else (if k < 1876 then (if k < 1872 then 0 else (if k < 1874 then (if k < 1873 then 0 else 1) else (if k < 1875 then 17 else 2))) else (if k < 1880 then (if k < 1878 then (if k < 1877 then 0 else 1) else 0) else 0)))) else (if k < 1917 then (if k < 1901 then (if k < 1893 then (if k < 1889 then 0 else (if k < 1891 then (if k < 1890 then 5 else 41) else (if k < 1892 then 42 else 0))) else (if k < 1897 then (if k < 1895 then (if k < 1894 then 39 else 0) else 0) else (if k < 1899 then 32 else (if k < 1900 then 32 else 0)))) else (if k < 1909 then (if k < 1905 then 0 else (if k < 1907 then (if k < 1906 then 1 else 17) else (if k < 1908 then 2 else 0))) else (if k < 1913 then (if k < 1911 then (if k < 1910 then 1 else 0) else 0) else 0))) else (if k < 1933 then 0 else (if k < 1941 then (if k < 1937 then (if k < 1935 then 0 else (if k < 1936 then 0 else 1)) else (if k < 1939 then (if k < 1938 then 3 else 2) else (if k < 1940 then 0 else 1))) else (if k < 1945 then (if k < 1943 then (if k < 1942 then 1 else 0) else 0) else 0))))) else (if k < 2015 then (if k < 1982 then (if k < 1966 then (if k < 1958 then (if k < 1954 then (if k < 1952 then 0 else (if k < 1953 then 5 else 43)) else (if k < 1956 then (if k < 1955 then 42 else 0) else 39)) else (if k < 1962 then (if k < 1960 then 0 else (if k < 1961 then 32 else 44)) else (if k < 1964 then (if k < 1963 then 32 else 0) else 0))) else (if k < 1974 then (if k < 1970 then (if k < 1968 then 0 else (if k < 1969 then 1 else 3)) else (if k < 1972 then (if k < 1971 then 2 else 0) else 1)) else 0)) else (if k < 1998 then 0 else (if k < 2006 then (if k < 2002 then (if k < 2000 then 0 else (if k < 2001 then 1 else 3)) else (if k < 2004 then (if k < 2003 then 2 else 0) else 1)) else 0))) else (if k < 2047 then (if k < 2031 then (if k < 2023 then (if k < 2019 then (if k < 2017 then (if k < 2016 then 0 else 5) else (if k < 2018 then 43 else 42)) else (if k < 2021 then (if k < 2020 then 0 else 39) else (if k < 2022 then 39 else 0))) else (if k < 2027 then (if k < 2025 then (if k < 2024 then 0 else 32) else (if k < 2026 then 44 else 32)) else 0)) else (if k < 2039 then (if k < 2035 then (if k < 2033 then (if k < 2032 then 0 else 1) else (if k < 2034 then 3 else 2)) else (if k < 2037 then (if k < 2036 then 0 else 1) else (if k < 2038 then 1 else 0))) else 0)) else (if k < 2063 then (if k < 2055 then 0 else (if k < 2059 then (if k < 2057 then 0 else (if k < 2058 then 0 else 1)) else (if k < 2061 then (if k < 2060 then 1 else 0) else (if k < 2062 then 2 else 3)))) else (if k < 2071 then (if k < 2067 then (if k < 2065 then (if k < 2064 then 1 else 0) else 0) else (if k < 2069 then 0 else (if k < 2070 then 32 else 44))) else (if k < 2075 then (if k < 2073 then (if k < 2072 then 32 else 0) else (if k < 2074 then 0 else 39)) else (if k < 2077 then (if k < 2076 then 39 else 0) else (if k < 2078 then 42 else (if k < 2079 then 43 else 5)))))))))))) else (if k < 3120 then (if k < 2600 then (if k < 2340 then (if k < 2210 then (if k < 2145 then (if k < 2112 then (if k < 2096 then (if k < 2088 then 0 else (if k < 2092 then (if k < 2090 then 0 else 1) else (if k < 2094 then (if k < 2093 then 0 else 2) else (if k < 2095 then 3 else 1)))) else 0) else (if k < 2128 then (if k < 2120 then 0 else (if k < 2124 then (if k < 2122 then 0 else 1) else (if k < 2126 then (if k < 2125 then 0 else 2) else (if k < 2127 then 3 else 1)))) else (if k < 2136 then (if k < 2132 then 0 else (if k < 2134 then (if k < 2133 then 0 else 32) else (if k < 2135 then 44 else 32))) else (if k < 2140 then (if k < 2138 then 0 else 39) else (if k < 2142 then (if k < 2141 then 0 else 42) else (if k < 2143 then 43 else (if k < 2144 then 5 else 0))))))) else (if k < 2177 then (if k < 2161 then (if k < 2153 then 0 else (if k < 2157 then (if k < 2155 then (if k < 2154 then 0 else 1) else (if k < 2156 then 1 else 0)) else (if k < 2159 then (if k < 2158 then 2 else 3) else (if k < 2160 then 1 else 0)))) else 0) else (if k < 2193 then (if k < 2185 then 0 else (if k < 2189 then (if k < 2187 then (if k < 2186 then 0 else 1) else (if k < 2188 then 0 else 2)) else (if k < 2191 then (if k < 2190 then 17 else 1) else 0))) else (if k < 2201 then (if k < 2197 then (if k < 2195 then 0 else (if k < 2196 then 0 else 32)) else (if k < 2199 then 32 else 0)) else (if k < 2205 then (if k < 2203 then (if k < 2202 then 0 else 39) else (if k < 2204 then 0 else 42)) else (if k < 2207 then (if k < 2206 then 41 else 5) else 0)))))) else (if k < 2275 then (if k < 2242 then (if k < 2226 then (if k < 2218 then 0 else (if k < 2222 then (if k < 2220 then (if k < 2219 then 1 else 0) else (if k < 2221 then 2 else 17)) else (if k < 2224 then (if k < 2223 then 1 else 0) else 0))) else 0) else (if k < 2258 then (if k < 2250 then 0 else (if k < 2254 then (if k < 2252 then (if k < 2251 then 1 else 0) else (if k < 2253 then 2 else 17)) else (if k < 2256 then (if k < 2255 then 1 else 0) else 0))) else (if k < 2266 then (if k < 2262 then (if k < 2260 then 0 else 32) else (if k < 2264 then (if k < 2263 then 32 else 0) else 0)) else (if k < 2270 then (if k < 2268 then (if k < 2267 then 39 else 0) else (if k < 2269 then 42 else 41)) else (if k < 2272 then (if k < 2271 then 5 else 0) else 0))))) else (if k < 2307 then (if k < 2291 then (if k < 2283 then (if k < 2279 then 0 else (if k < 2281 then 0 else (if k < 2282 then 0 else 1))) else (if k < 2287 then (if k < 2285 then (if k < 2284 then 0 else 2) else (if k < 2286 then 17 else 1)) else 0)) else 0) else (if k < 2323 then (if k < 2315 then (if k < 2311 then 0 else (if k < 2313 then 0 else 1)) else (if k < 2319 then (if k < 2317 then (if k < 2316 then 1 else 0) else (if k < 2318 then 1 else 0)) else 0)) else (if k < 2331 then (if k < 2327 then (if k < 2325 then 0 else (if k < 2326 then 32 else 0)) else (if k < 2329 then 0 else (if k < 2330 then 39 else 40))) else (if k < 2335 then (if k < 2333 then (if k < 2332 then 37 else 0) else (if k < 2334 then 5 else 0)) else 0)))))) else (if k < 2470 then (if k < 2405 then (if k < 2372 then (if k < 2356 then (if k < 2348 then (if k < 2344 then 0 else (if k < 2346 then (if k < 2345 then 0 else 1) else 1)) else (if k < 2352 then (if k < 2350 then (if k < 2349 then 0 else 1) else 0) else 0)) else 0) else (if k < 2388 then (if k < 2380 then (if k < 2376 then 0 else (if k < 2378 then (if k < 2377 then 0 else 1) else 1)) else (if k < 2384 then (if k < 2382 then (if k < 2381 then 0 else 1) else 0) else 0)) else (if k < 2396 then (if k < 2392 then (if k < 2390 then (if k < 2389 then 0 else 32) else 0) else (if k < 2394 then (if k < 2393 then 0 else 39) else (if k < 2395 then 40 else 37))) else (if k < 2400 then (if k < 2398 then (if k < 2397 then 0 else 5) else 0) else 0)))) else (if k < 2437 then (if k < 2421 then (if k < 2413 then (if k < 2409 then 0 else (if k < 2411 then 1 else (if k < 2412 then 1 else 0))) else (if k < 2417 then (if k < 2415 then (if k < 2414 then 1 else 0) else 0) else 0)) else 0) else (if k < 2453 then (if k < 2445 then (if k < 2441 then (if k < 2439 then 0 else (if k < 2440 then 0 else 1)) else (if k < 2443 then (if k < 2442 then 2 else 1) else (if k < 2444 then 0 else 1))) else (if k < 2449 then (if k < 2447 then (if k < 2446 then 1 else 0) else 0) else (if k < 2451 then 0 else (if k < 2452 then 0 else 32)))) else (if k < 2461 then (if k < 2457 then (if k < 2455 then (if k < 2454 then 32 else 0) else (if k < 2456 then 0 else 39)) else (if k < 2459 then (if k < 2458 then 38 else 37) else (if k < 2460 then 0 else 5))) else (if k < 2465 then (if k < 2463 then (if k < 2462 then 5 else 0) else 0) else 0))))) else (if k < 2535 then (if k < 2502 then (if k < 2486 then (if k < 2478 then (if k < 2474 then (if k < 2472 then 0 else (if k < 2473 then 1 else 2)) else (if k < 2476 then (if k < 2475 then 1 else 0) else 1)) else 0) else 0) else (if k < 2518 then (if k < 2510 then (if k < 2506 then (if k < 2504 then 0 else (if k < 2505 then 1 else 2)) else (if k < 2508 then (if k < 2507 then 1 else 0) else 1)) else (if k < 2514 then 0 else (if k < 2516 then 0 else 32))) else (if k < 2526 then (if k < 2522 then (if k < 2520 then 0 else (if k < 2521 then 39 else 38)) else (if k < 2524 then (if k < 2523 then 37 else 0) else 5)) else 0))) else (if k < 2567 then (if k < 2551 then (if k < 2543 then (if k < 2539 then (if k < 2537 then (if k < 2536 then 0 else 1) else (if k < 2538 then 2 else 1)) else (if k < 2541 then (if k < 2540 then 0 else 1) else (if k < 2542 then 1 else 0))) else 0) else 0) else (if k < 2583 then (if k < 2575 then (if k < 2571 then (if k < 2569 then 0 else (if k < 2570 then 0 else 1)) else (if k < 2573 then (if k < 2572 then 1 else 0) else 0)) else (if k < 2579 then (if k < 2577 then 0 else (if k < 2578 then 0 else 32)) else (if k < 2581 then (if k < 2580 then 32 else 0) else (if k < 2582 then 35 else 36)))) else (if k < 2591 then (if k < 2587 then (if k < 2585 then (if k < 2584 then 29 else 0) else (if k < 2586 then 0 else 5)) else (if k < 2589 then (if k < 2588 then 5 else 0) else 0)) else 0)))))) else (if k < 2860 then (if k < 2730 then (if k < 2665 then (if k < 2632 then (if k < 2616 then (if k < 2608 then (if k < 2604 then (if k < 2602 then 0 else 1) else 0) else 0) else 0) else (if k < 2648 then (if k < 2640 then (if k < 2636 then (if k < 2634 then 0 else 1) else 0) else (if k < 2644 then (if k < 2642 then 0 else 32) else (if k < 2646 then (if k < 2645 then 0 else 35) else (if k < 2647 then 36 else 29)))) else (if k < 2656 then (if k < 2652 then (if k < 2650 then 0 else 5) else 0) else 0))) else (if k < 2697 then (if k < 2681 then (if k < 2673 then (if k < 2669 then (if k < 2667 then (if k < 2666 then 0 else 1) else (if k < 2668 then 1 else 0)) else 0) else 0) else 0) else (if k < 2713 then (if k < 2705 then (if k < 2701 then (if k < 2699 then (if k < 2698 then 0 else 1) else 0) else 0) else (if k < 2709 then (if k < 2707 then (if k < 2706 then 0 else 32) else (if k < 2708 then 0 else 35)) else (if k < 2711 then (if k < 2710 then 34 else 29) else 0))) else (if k < 2721 then (if k < 2717 then (if k < 2715 then (if k < 2714 then 0 else 5) else 0) else 0) else 0)))) else (if k < 2795 then (if k < 2762 then (if k < 2746 then (if k < 2738 then (if k < 2734 then (if k < 2732 then (if k < 2731 then 1 else 0) else 0) else 0) else 0) else 0) else (if k < 2778 then (if k < 2770 then (if k < 2766 then (if k < 2764 then (if k < 2763 then 1 else 0) else 0) else 0) else (if k < 2774 then (if k < 2772 then (if k < 2771 then 32 else 0) else (if k < 2773 then 35 else 34)) else (if k < 2776 then (if k < 2775 then 29 else 0) else 0))) else (if k < 2786 then (if k < 2782 then (if k < 2780 then (if k < 2779 then 5 else 0) else 0) else 0) else (if k < 2790 then 0 else (if k < 2792 then 0 else (if k < 2793 then 0 else (if k < 2794 then 0 else 1))))))) else (if k < 2827 then (if k < 2811 then 0 else (if k < 2819 then 0 else (if k < 2823 then 0 else (if k < 2825 then 0 else 1)))) else (if k < 2843 then (if k < 2835 then (if k < 2831 then (if k < 2829 then (if k < 2828 then 1 else 0) else 0) else (if k < 2833 then 0 else (if k < 2834 then 32 else 33))) else (if k < 2839 then (if k < 2837 then (if k < 2836 then 30 else 0) else (if k < 2838 then 29 else 0)) else (if k < 2841 then 0 else 5))) else (if k < 2851 then (if k < 2847 then (if k < 2845 then (if k < 2844 then 5 else 0) else 0) else 0) else (if k < 2855 then 0 else (if k < 2857 then 0 else 1))))))) else (if k < 2990 then (if k < 2925 then (if k < 2892 then (if k < 2876 then 0 else (if k < 2884 then 0 else (if k < 2888 then 0 else (if k < 2890 then (if k < 2889 then 0 else 1) else 1)))) else (if k < 2908 then (if k < 2900 then (if k < 2896 then 0 else (if k < 2898 then (if k < 2897 then 0 else 32) else (if k < 2899 then 33 else 30))) else (if k < 2904 then (if k < 2902 then (if k < 2901 then 0 else 29) else 0) else (if k < 2906 then (if k < 2905 then 0 else 5) else 5))) else (if k < 2916 then 0 else (if k < 2920 then 0 else (if k < 2922 then (if k < 2921 then 0 else 1) else (if k < 2923 then 1 else (if k < 2924 then 1 else 0))))))) else (if k < 2957 then (if k < 2941 then 0 else (if k < 2949 then 0 else (if k < 2953 then (if k < 2951 then 0 else (if k < 2952 then 0 else 1)) else (if k < 2955 then (if k < 2954 then 2 else 1) else 0)))) else (if k < 2973 then (if k < 2965 then (if k < 2961 then (if k < 2959 then 0 else (if k < 2960 then 0 else 32)) else (if k < 2963 then (if k < 2962 then 31 else 30) else (if k < 2964 then 0 else 29))) else (if k < 2969 then (if k < 2967 then (if k < 2966 then 29 else 0) else (if k < 2968 then 0 else 5)) else (if k < 2971 then (if k < 2970 then 6 else 5) else 0))) else (if k < 2981 then 0 else (if k < 2985 then (if k < 2983 then 0 else (if k < 2984 then 0 else 1)) else (if k < 2987 then (if k < 2986 then 2 else 1) else 0)))))) else (if k < 3055 then (if k < 3022 then (if k < 3006 then 0 else (if k < 3014 then 0 else (if k < 3018 then (if k < 3016 then 0 else (if k < 3017 then 1 else 2)) else (if k < 3020 then (if k < 3019 then 1 else 0) else 0)))) else (if k < 3038 then (if k < 3030 then (if k < 3026 then (if k < 3024 then 0 else (if k < 3025 then 32 else 31)) else (if k < 3028 then (if k < 3027 then 30 else 0) else 29)) else (if k < 3034 then (if k < 3032 then 0 else (if k < 3033 then 5 else 6)) else (if k < 3036 then (if k < 3035 then 5 else 0) else 0))) else (if k < 3046 then 0 else (if k < 3050 then (if k < 3048 then 0 else (if k < 3049 then 1 else 2)) else (if k < 3052 then (if k < 3051 then 1 else 0) else 0))))) else (if k < 3087 then (if k < 3071 then 0 else (if k < 3079 then (if k < 3075 then 0 else (if k < 3077 then 0 else (if k < 3078 then 1 else 2))) else (if k < 3083 then (if k < 3081 then (if k < 3080 then 1 else 0) else (if k < 3082 then 0 else 24)) else (if k < 3085 then (if k < 3084 then 24 else 0) else (if k < 3086 then 27 else 28))))) else (if k < 3103 then (if k < 3095 then (if k < 3091 then (if k < 3089 then (if k < 3088 then 8 else 0) else 0) else (if k < 3093 then 0 else (if k < 3094 then 5 else 6))) else (if k < 3099 then (if k < 3097 then (if k < 3096 then 5 else 0) else 0) else 0)) else (if k < 3111 then (if k < 3107 then 0 else (if k < 3109 then 0 else (if k < 3110 then 1 else 2))) else (if k < 3115 then (if k < 3113 then (if k < 3112 then 1 else 0) else (if k < 3114 then 0 else 1)) else (if k < 3117 then (if k < 3116 then 1 else 0) else (if k < 3118 then 2 else (if k < 3119 then 3 else 1))))))))))) else (if k < 3640 then (if k < 3380 then (if k < 3250 then (if k < 3185 then (if k < 3152 then (if k < 3136 then 0 else (if k < 3144 then (if k < 3140 then 0 else (if k < 3142 then (if k < 3141 then 0 else 1) else (if k < 3143 then 2 else 1))) else (if k < 3148 then (if k < 3146 then 0 else 24) else (if k < 3150 then (if k < 3149 then 0 else 27) else (if k < 3151 then 28 else 8))))) else (if k < 3168 then (if k < 3160 then (if k < 3156 then 0 else (if k < 3158 then (if k < 3157 then 0 else 5) else (if k < 3159 then 6 else 5))) else 0) else (if k < 3176 then (if k < 3172 then 0 else (if k < 3174 then (if k < 3173 then 0 else 1) else (if k < 3175 then 2 else 1))) else (if k < 3180 then (if k < 3178 then 0 else 1) else (if k < 3182 then (if k < 3181 then 0 else 2) else (if k < 3183 then 3 else (if k < 3184 then 1 else 0))))))) else (if k < 3217 then (if k < 3201 then 0 else (if k < 3209 then (if k < 3205 then (if k < 3203 then 0 else (if k < 3204 then 0 else 1)) else (if k < 3207 then 1 else 0)) else (if k < 3213 then (if k < 3211 then (if k < 3210 then 0 else 24) else (if k < 3212 then 0 else 27)) else (if k < 3215 then (if k < 3214 then 26 else 8) else 0)))) else (if k < 3233 then (if k < 3225 then (if k < 3221 then (if k < 3219 then 0 else (if k < 3220 then 0 else 5)) else (if k < 3223 then 5 else 0)) else 0) else (if k < 3241 then (if k < 3237 then (if k < 3235 then 0 else (if k < 3236 then 0 else 1)) else (if k < 3239 then 1 else 0)) else (if k < 3245 then (if k < 3243 then (if k < 3242 then 0 else 1) else (if k < 3244 then 0 else 2)) else (if k < 3247 then (if k < 3246 then 17 else 1) else 0)))))) else (if k < 3315 then (if k < 3282 then (if k < 3266 then 0 else (if k < 3274 then (if k < 3270 then (if k < 3268 then 0 else 1) else (if k < 3272 then (if k < 3271 then 1 else 0) else 0)) else (if k < 3278 then (if k < 3276 then (if k < 3275 then 24 else 0) else (if k < 3277 then 27 else 26)) else (if k < 3280 then (if k < 3279 then 8 else 0) else 0)))) else (if k < 3298 then (if k < 3290 then (if k < 3286 then (if k < 3284 then 0 else 5) else (if k < 3288 then (if k < 3287 then 5 else 0) else 0)) else 0) else (if k < 3306 then (if k < 3302 then (if k < 3300 then 0 else 1) else (if k < 3304 then (if k < 3303 then 1 else 0) else 0)) else (if k < 3310 then (if k < 3308 then (if k < 3307 then 1 else 0) else (if k < 3309 then 2 else 17)) else (if k < 3312 then (if k < 3311 then 1 else 0) else 0))))) else (if k < 3347 then (if k < 3331 then 0 else (if k < 3339 then (if k < 3335 then (if k < 3333 then 0 else (if k < 3334 then 1 else 0)) else (if k < 3337 then 0 else (if k < 3338 then 24 else 25))) else (if k < 3343 then (if k < 3341 then (if k < 3340 then 22 else 0) else (if k < 3342 then 8 else 0)) else 0))) else (if k < 3363 then (if k < 3355 then (if k < 3351 then (if k < 3349 then 0 else (if k < 3350 then 5 else 0)) else 0) else 0) else (if k < 3371 then (if k < 3367 then (if k < 3365 then 0 else (if k < 3366 then 1 else 0)) else (if k < 3369 then 0 else 1)) else (if k < 3375 then (if k < 3373 then (if k < 3372 then 1 else 0) else (if k < 3374 then 1 else 0)) else 0)))))) else (if k < 3510 then (if k < 3445 then (if k < 3412 then (if k < 3396 then 0 else (if k < 3404 then (if k < 3400 then (if k < 3398 then (if k < 3397 then 0 else 1) else 0) else (if k < 3402 then (if k < 3401 then 0 else 24) else (if k < 3403 then 25 else 22))) else (if k < 3408 then (if k < 3406 then (if k < 3405 then 0 else 8) else 0) else 0))) else (if k < 3428 then (if k < 3420 then (if k < 3416 then (if k < 3414 then (if k < 3413 then 0 else 5) else 0) else 0) else 0) else (if k < 3436 then (if k < 3432 then (if k < 3430 then (if k < 3429 then 0 else 1) else 0) else (if k < 3434 then (if k < 3433 then 0 else 1) else 1)) else (if k < 3440 then (if k < 3438 then (if k < 3437 then 0 else 1) else 0) else 0)))) else (if k < 3477 then (if k < 3461 then (if k < 3453 then 0 else (if k < 3457 then 0 else (if k < 3459 then 0 else (if k < 3460 then 0 else 1)))) else (if k < 3469 then (if k < 3465 then (if k < 3463 then (if k < 3462 then 1 else 0) else (if k < 3464 then 0 else 24)) else (if k < 3467 then (if k < 3466 then 23 else 22) else (if k < 3468 then 0 else 8))) else (if k < 3473 then (if k < 3471 then (if k < 3470 then 8 else 0) else 0) else (if k < 3475 then 0 else (if k < 3476 then 0 else 5))))) else (if k < 3493 then (if k < 3485 then (if k < 3481 then (if k < 3479 then (if k < 3478 then 5 else 0) else 0) else 0) else (if k < 3489 then 0 else (if k < 3491 then 0 else (if k < 3492 then 0 else 1)))) else (if k < 3501 then (if k < 3497 then (if k < 3495 then (if k < 3494 then 1 else 0) else (if k < 3496 then 0 else 1)) else (if k < 3499 then (if k < 3498 then 2 else 1) else (if k < 3500 then 0 else 1))) else (if k < 3505 then (if k < 3503 then (if k < 3502 then 1 else 0) else 0) else 0))))) else (if k < 3575 then (if k < 3542 then (if k < 3526 then (if k < 3518 then 0 else (if k < 3522 then 0 else (if k < 3524 then 0 else 1))) else (if k < 3534 then (if k < 3530 then (if k < 3528 then 0 else (if k < 3529 then 24 else 23)) else (if k < 3532 then (if k < 3531 then 22 else 0) else 8)) else (if k < 3538 then 0 else (if k < 3540 then 0 else 5)))) else (if k < 3558 then (if k < 3550 then 0 else (if k < 3554 then 0 else (if k < 3556 then 0 else 1))) else (if k < 3566 then (if k < 3562 then (if k < 3560 then 0 else (if k < 3561 then 1 else 2)) else (if k < 3564 then (if k < 3563 then 1 else 0) else 1)) else 0))) else (if k < 3607 then (if k < 3591 then (if k < 3583 then 0 else (if k < 3587 then (if k < 3585 then 0 else (if k < 3586 then 0 else 1)) else (if k < 3589 then (if k < 3588 then 1 else 0) else (if k < 3590 then 19 else 21)))) else (if k < 3599 then (if k < 3595 then (if k < 3593 then (if k < 3592 then 10 else 0) else (if k < 3594 then 0 else 8)) else (if k < 3597 then (if k < 3596 then 8 else 0) else 0)) else (if k < 3603 then (if k < 3601 then 0 else (if k < 3602 then 0 else 5)) else (if k < 3605 then (if k < 3604 then 5 else 0) else (if k < 3606 then 5 else 6))))) else (if k < 3623 then (if k < 3615 then (if k < 3611 then (if k < 3609 then (if k < 3608 then 5 else 0) else 0) else 0) else (if k < 3619 then (if k < 3617 then 0 else (if k < 3618 then 0 else 1)) else (if k < 3621 then (if k < 3620 then 1 else 0) else (if k < 3622 then 17 else 20)))) else (if k < 3631 then (if k < 3627 then (if k < 3625 then (if k < 3624 then 2 else 0) else (if k < 3626 then 0 else 1)) else (if k < 3629 then (if k < 3628 then 1 else 0) else 0)) else 0)))))) else (if k < 3900 then (if k < 3770 then (if k < 3705 then (if k < 3672 then (if k < 3656 then (if k < 3648 then 0 else (if k < 3652 then (if k < 3650 then 0 else 1) else (if k < 3654 then (if k < 3653 then 0 else 19) else (if k < 3655 then 21 else 10)))) else (if k < 3664 then (if k < 3660 then (if k < 3658 then 0 else 8) else 0) else (if k < 3668 then (if k < 3666 then 0 else 5) else (if k < 3670 then (if k < 3669 then 0 else 5) else (if k < 3671 then 6 else 5))))) else (if k < 3688 then (if k < 3680 then 0 else (if k < 3684 then (if k < 3682 then 0 else 1) else (if k < 3686 then (if k < 3685 then 0 else 17) else (if k < 3687 then 20 else 2)))) else (if k < 3696 then (if k < 3692 then (if k < 3690 then 0 else 1) else 0) else 0))) else (if k < 3737 then (if k < 3721 then (if k < 3713 then 0 else (if k < 3717 then (if k < 3715 then (if k < 3714 then 0 else 1) else (if k < 3716 then 0 else 19)) else (if k < 3719 then (if k < 3718 then 18 else 10) else 0))) else (if k < 3729 then (if k < 3725 then (if k < 3723 then (if k < 3722 then 0 else 8) else 0) else 0) else (if k < 3733 then (if k < 3731 then (if k < 3730 then 0 else 5) else (if k < 3732 then 0 else 5)) else (if k < 3735 then 5 else 0)))) else (if k < 3753 then (if k < 3745 then 0 else (if k < 3749 then (if k < 3747 then (if k < 3746 then 0 else 1) else (if k < 3748 then 0 else 17)) else (if k < 3751 then (if k < 3750 then 16 else 2) else 0))) else (if k < 3761 then (if k < 3757 then (if k < 3755 then (if k < 3754 then 0 else 1) else 0) else 0) else 0)))) else (if k < 3835 then (if k < 3802 then (if k < 3786 then (if k < 3778 then 0 else (if k < 3782 then (if k < 3780 then (if k < 3779 then 1 else 0) else (if k < 3781 then 19 else 18)) else (if k < 3784 then (if k < 3783 then 10 else 0) else 0))) else (if k < 3794 then (if k < 3790 then (if k < 3788 then (if k < 3787 then 8 else 0) else 0) else 0) else (if k < 3798 then (if k < 3796 then (if k < 3795 then 5 else 0) else 5) else (if k < 3800 then (if k < 3799 then 5 else 0) else 0)))) else (if k < 3818 then (if k < 3810 then 0 else (if k < 3814 then (if k < 3812 then (if k < 3811 then 1 else 0) else (if k < 3813 then 17 else 16)) else (if k < 3816 then (if k < 3815 then 2 else 0) else 0))) else (if k < 3826 then (if k < 3822 then (if k < 3820 then (if k < 3819 then 1 else 0) else 0) else 0) else 0))) else (if k < 3867 then (if k < 3851 then (if k < 3843 then (if k < 3839 then 0 else (if k < 3841 then 0 else (if k < 3842 then 1 else 15))) else (if k < 3847 then (if k < 3845 then (if k < 3844 then 11 else 0) else (if k < 3846 then 10 else 0)) else (if k < 3849 then 0 else 8))) else (if k < 3859 then (if k < 3855 then (if k < 3853 then (if k < 3852 then 8 else 0) else 0) else (if k < 3857 then 0 else (if k < 3858 then 5 else 14))) else (if k < 3863 then (if k < 3861 then (if k < 3860 then 6 else 0) else (if k < 3862 then 5 else 0)) else 0))) else (if k < 3883 then (if k < 3875 then (if k < 3871 then 0 else (if k < 3873 then 0 else (if k < 3874 then 1 else 13))) else (if k < 3879 then (if k < 3877 then (if k < 3876 then 3 else 0) else (if k < 3878 then 2 else 0)) else (if k < 3881 then 0 else 1))) else (if k < 3891 then (if k < 3887 then (if k < 3885 then (if k < 3884 then 1 else 0) else 0) else 0) else 0))))) else (if k < 4030 then (if k < 3965 then (if k < 3932 then (if k < 3916 then (if k < 3908 then (if k < 3904 then 0 else (if k < 3906 then (if k < 3905 then 0 else 1) else (if k < 3907 then 15 else 11))) else (if k < 3912 then (if k < 3910 then (if k < 3909 then 0 else 10) else 0) else (if k < 3914 then (if k < 3913 then 0 else 8) else 8))) else (if k < 3924 then (if k < 3920 then 0 else (if k < 3922 then (if k < 3921 then 0 else 5) else (if k < 3923 then 14 else 6))) else (if k < 3928 then (if k < 3926 then (if k < 3925 then 0 else 5) else 0) else 0))) else (if k < 3948 then (if k < 3940 then (if k < 3936 then 0 else (if k < 3938 then (if k < 3937 then 0 else 1) else (if k < 3939 then 13 else 3))) else (if k < 3944 then (if k < 3942 then (if k < 3941 then 0 else 2) else 0) else (if k < 3946 then (if k < 3945 then 0 else 1) else 1))) else 0)) else (if k < 3997 then (if k < 3981 then (if k < 3973 then (if k < 3969 then (if k < 3967 then 0 else (if k < 3968 then 0 else 1)) else (if k < 3971 then (if k < 3970 then 12 else 11) else (if k < 3972 then 0 else 10))) else (if k < 3977 then (if k < 3975 then (if k < 3974 then 10 else 0) else (if k < 3976 then 0 else 8)) else (if k < 3979 then (if k < 3978 then 9 else 8) else 0))) else (if k < 3989 then (if k < 3985 then (if k < 3983 then 0 else (if k < 3984 then 0 else 5)) else (if k < 3987 then (if k < 3986 then 7 else 6) else (if k < 3988 then 0 else 5))) else (if k < 3993 then (if k < 3991 then (if k < 3990 then 5 else 0) else 0) else 0))) else (if k < 4013 then (if k < 4005 then (if k < 4001 then (if k < 3999 then 0 else (if k < 4000 then 0 else 1)) else (if k < 4003 then (if k < 4002 then 4 else 3) else (if k < 4004 then 0 else 2))) else (if k < 4009 then (if k < 4007 then (if k < 4006 then 2 else 0) else (if k < 4008 then 0 else 1)) else (if k < 4011 then (if k < 4010 then 2 else 1) else 0))) else 0))) else (if k < 4095 then (if k < 4062 then (if k < 4046 then (if k < 4038 then (if k < 4034 then (if k < 4032 then 0 else (if k < 4033 then 1 else 12)) else (if k < 4036 then (if k < 4035 then 11 else 0) else 10)) else (if k < 4042 then (if k < 4040 then 0 else (if k < 4041 then 8 else 9)) else (if k < 4044 then (if k < 4043 then 8 else 0) else 0))) else (if k < 4054 then (if k < 4050 then (if k < 4048 then 0 else (if k < 4049 then 5 else 7)) else (if k < 4052 then (if k < 4051 then 6 else 0) else 5)) else 0)) else (if k < 4078 then (if k < 4070 then (if k < 4066 then (if k < 4064 then 0 else (if k < 4065 then 1 else 4)) else (if k < 4068 then (if k < 4067 then 3 else 0) else 2)) else (if k < 4074 then (if k < 4072 then 0 else (if k < 4073 then 1 else 2)) else (if k < 4076 then (if k < 4075 then 1 else 0) else 0))) else 0)) else (if k < 4127 then (if k < 4111 then (if k < 4103 then (if k < 4099 then (if k < 4097 then (if k < 4096 then 0 else 1) else (if k < 4098 then 12 else 15)) else (if k < 4101 then (if k < 4100 then 11 else 19) else (if k < 4102 then 18 else 21))) else (if k < 4107 then (if k < 4105 then (if k < 4104 then 10 else 24) else (if k < 4106 then 23 else 25)) else (if k < 4109 then (if k < 4108 then 22 else 27) else (if k < 4110 then 26 else 28)))) else (if k < 4119 then (if k < 4115 then (if k < 4113 then (if k < 4112 then 8 else 32) else (if k < 4114 then 31 else 33)) else (if k < 4117 then (if k < 4116 then 30 else 35) else (if k < 4118 then 34 else 36))) else (if k < 4123 then (if k < 4121 then (if k < 4120 then 29 else 39) else (if k < 4122 then 38 else 40)) else (if k < 4125 then (if k < 4124 then 37 else 42) else (if k < 4126 then 41 else 43))))) else (if k < 4143 then (if k < 4135 then (if k < 4131 then (if k < 4129 then 5 else (if k < 4130 then 43 else 41)) else (if k < 4133 then (if k < 4132 then 42 else 37) else (if k < 4134 then 40 else 38))) else (if k < 4139 then (if k < 4137 then (if k < 4136 then 39 else 29) else (if k < 4138 then 36 else 34)) else (if k < 4141 then (if k < 4140 then 35 else 30) else (if k < 4142 then 33 else 31)))) else (if k < 4151 then (if k < 4147 then (if k < 4145 then (if k < 4144 then 32 else 8) else (if k < 4146 then 28 else 26)) else (if k < 4149 then (if k < 4148 then 27 else 22) else (if k < 4150 then 25 else 23))) else (if k < 4155 then (if k < 4153 then (if k < 4152 then 24 else 10) else (if k < 4154 then 21 else 18)) else (if k < 4157 then (if k < 4156 then 19 else 11) else (if k < 4158 then 15 else (if k < 4159 then 12 else 1)))))))))))))
def classOf (p : Option Col) (c : Col) : ℕ := (classIndex (pairCode p c)).val
def qChildren (k : ℕ) : List ℕ := if k < 45 then (if k < 22 then (if k < 11 then (if k < 5 then (if k < 2 then (if k < 1 then [] else [1,1]) else (if k < 3 then [1,1,1,1] else (if k < 4 then [1,1,2,2] else [1,1,3,3]))) else (if k < 8 then (if k < 6 then [1,1,5] else (if k < 7 then [1,1,1,1,5,5] else [1,1,2,2,5,6])) else (if k < 9 then [1,1,1,8] else (if k < 10 then [1,1,1,1,1,1,8,8] else [1,1,2,10])))) else (if k < 16 then (if k < 13 then (if k < 12 then [1,1,3,11] else [1,1,4,12]) else (if k < 14 then [1,1,2,2,17,17] else (if k < 15 then [1,1,1,1,1,1,5,5,5] else [1,1,3,11,13,15]))) else (if k < 19 then (if k < 17 then [1,1,1,1,1,1,1,1] else (if k < 18 then [1,1,1,1,1,1] else [1,1,2,10,16,17,18,19])) else (if k < 20 then [1,1,2,10,17,19] else (if k < 21 then [1,1,1,1,1,1,2,2] else [1,1,1,1,2,10,20,21]))))) else (if k < 33 then (if k < 27 then (if k < 24 then (if k < 23 then [1,1,1,1,1,8,22,24] else [1,1,1,1,1,1,1,2,8,8,23,24]) else (if k < 25 then [1,1,1,1,8,24] else (if k < 26 then [1,1,1,1,1,1,8,22,24,25] else [1,1,1,1,1,1,1,2,8,17,26,27]))) else (if k < 30 then (if k < 28 then [1,1,1,1,1,2,8,27] else (if k < 29 then [1,1,1,2,2,3,8,28] else [1,1,5,29,32])) else (if k < 31 then [1,1,1,1,5,5,30,32] else (if k < 32 then [1,1,2,2,5,6,31,32] else [1,1,5,32])))) else (if k < 39 then (if k < 36 then (if k < 34 then [1,1,1,1,1,1,5,5,5,30,32,33] else (if k < 35 then [1,1,5,29,32,34,35] else [1,1,5,29,32,35])) else (if k < 37 then [1,1,1,1,5,5,29,32,32,36] else (if k < 38 then [1,1,1,1,1,1,5,37,39] else [1,1,1,1,1,1,2,2,5,5,38,39]))) else (if k < 42 then (if k < 40 then [1,1,1,1,5,39] else (if k < 41 then [1,1,1,1,1,1,1,1,5,37,39,40] else [1,1,2,2,5,17,17,41,42])) else (if k < 43 then [1,1,2,2,5,42] else (if k < 44 then [1,1,3,3,5,43] else [1,1,1,1,5,5,32,32])))))) else []
def colRep (k : Fin 64) : Col := fun i => ⟨k.val / 2^i.val % 2, Nat.mod_lt _ (by decide)⟩
def prevRep (k : Fin 65) : Option Col := if h : k.val < 64 then some (colRep ⟨k.val,h⟩) else none
def colBlock (b : Fin 4) (i : Fin 16) : Col := colRep ⟨16*b.val+i.val,by omega⟩
def actualLive (p : Option Col) (c : Col) : List ℕ :=
  ((List.ofFn colRep).filter (fun d => TT p c (some d) && classOf (some c) d != 0)).map (classOf (some c))

set_option maxRecDepth 3000 in
def colRep_bijective : Function.Bijective colRep := by decide +kernel

theorem classOf_lt (p : Option Col) (c : Col) : classOf p c < 45 := (classIndex (pairCode p c)).isLt

theorem qChildren_zero : qChildren 0 = [] := rfl

theorem qChildren_lt : ∀ i < 45, ∀ j ∈ qChildren i, j < 45 := by
  intro i hi
  interval_cases i <;> simp [qChildren]

theorem prevRep_surjective : Function.Surjective prevRep := by
  intro p
  cases p with
  | none => exact ⟨64,rfl⟩
  | some c =>
    obtain ⟨i,hi⟩ := colRep_bijective.2 c
    refine ⟨⟨i.val,by omega⟩,?_⟩
    simpa [prevRep,i.isLt] using congrArg some hi

theorem colBlock_surjective (c : Col) : ∃ b i, colBlock b i = c := by
  obtain ⟨k,hk⟩ := colRep_bijective.2 c
  refine ⟨⟨k.val/16,by omega⟩,⟨k.val%16,Nat.mod_lt _ (by decide)⟩,?_⟩
  change colRep ⟨16*(k.val/16)+k.val%16,_⟩ = c
  exact (congrArg colRep (Fin.ext (by dsimp; omega))).trans hk

end OMA.S_oeis_a208641

-- Component: A208641ClassCertificate

namespace OMA.S_oeis_a208641

/- Each certificate checks sixteen current columns for one fixed previous column.
   Proof-valued definitions serialize kernel checking and keep memory bounded. -/

set_option maxRecDepth 3000 in
def rowCert_0_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 0) (colBlock 0 i) = if classOf (prevRep 0) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 0) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 0) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_0_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 0) (colBlock 1 i) = if classOf (prevRep 0) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 0) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 0) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_0_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 0) (colBlock 2 i) = if classOf (prevRep 0) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 0) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 0) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_0_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 0) (colBlock 3 i) = if classOf (prevRep 0) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 0) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 0) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_1_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 1) (colBlock 0 i) = if classOf (prevRep 1) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 1) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 1) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_1_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 1) (colBlock 1 i) = if classOf (prevRep 1) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 1) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 1) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_1_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 1) (colBlock 2 i) = if classOf (prevRep 1) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 1) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 1) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_1_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 1) (colBlock 3 i) = if classOf (prevRep 1) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 1) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 1) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_2_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 2) (colBlock 0 i) = if classOf (prevRep 2) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 2) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 2) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_2_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 2) (colBlock 1 i) = if classOf (prevRep 2) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 2) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 2) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_2_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 2) (colBlock 2 i) = if classOf (prevRep 2) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 2) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 2) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_2_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 2) (colBlock 3 i) = if classOf (prevRep 2) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 2) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 2) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_3_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 3) (colBlock 0 i) = if classOf (prevRep 3) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 3) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 3) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_3_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 3) (colBlock 1 i) = if classOf (prevRep 3) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 3) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 3) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_3_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 3) (colBlock 2 i) = if classOf (prevRep 3) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 3) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 3) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_3_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 3) (colBlock 3 i) = if classOf (prevRep 3) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 3) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 3) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_4_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 4) (colBlock 0 i) = if classOf (prevRep 4) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 4) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 4) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_4_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 4) (colBlock 1 i) = if classOf (prevRep 4) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 4) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 4) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_4_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 4) (colBlock 2 i) = if classOf (prevRep 4) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 4) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 4) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_4_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 4) (colBlock 3 i) = if classOf (prevRep 4) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 4) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 4) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_5_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 5) (colBlock 0 i) = if classOf (prevRep 5) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 5) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 5) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_5_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 5) (colBlock 1 i) = if classOf (prevRep 5) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 5) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 5) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_5_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 5) (colBlock 2 i) = if classOf (prevRep 5) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 5) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 5) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_5_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 5) (colBlock 3 i) = if classOf (prevRep 5) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 5) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 5) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_6_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 6) (colBlock 0 i) = if classOf (prevRep 6) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 6) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 6) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_6_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 6) (colBlock 1 i) = if classOf (prevRep 6) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 6) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 6) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_6_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 6) (colBlock 2 i) = if classOf (prevRep 6) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 6) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 6) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_6_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 6) (colBlock 3 i) = if classOf (prevRep 6) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 6) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 6) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_7_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 7) (colBlock 0 i) = if classOf (prevRep 7) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 7) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 7) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_7_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 7) (colBlock 1 i) = if classOf (prevRep 7) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 7) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 7) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_7_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 7) (colBlock 2 i) = if classOf (prevRep 7) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 7) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 7) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_7_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 7) (colBlock 3 i) = if classOf (prevRep 7) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 7) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 7) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_8_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 8) (colBlock 0 i) = if classOf (prevRep 8) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 8) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 8) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_8_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 8) (colBlock 1 i) = if classOf (prevRep 8) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 8) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 8) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_8_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 8) (colBlock 2 i) = if classOf (prevRep 8) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 8) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 8) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_8_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 8) (colBlock 3 i) = if classOf (prevRep 8) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 8) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 8) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_9_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 9) (colBlock 0 i) = if classOf (prevRep 9) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 9) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 9) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_9_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 9) (colBlock 1 i) = if classOf (prevRep 9) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 9) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 9) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_9_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 9) (colBlock 2 i) = if classOf (prevRep 9) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 9) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 9) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_9_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 9) (colBlock 3 i) = if classOf (prevRep 9) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 9) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 9) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_10_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 10) (colBlock 0 i) = if classOf (prevRep 10) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 10) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 10) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_10_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 10) (colBlock 1 i) = if classOf (prevRep 10) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 10) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 10) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_10_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 10) (colBlock 2 i) = if classOf (prevRep 10) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 10) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 10) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_10_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 10) (colBlock 3 i) = if classOf (prevRep 10) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 10) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 10) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_11_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 11) (colBlock 0 i) = if classOf (prevRep 11) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 11) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 11) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_11_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 11) (colBlock 1 i) = if classOf (prevRep 11) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 11) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 11) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_11_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 11) (colBlock 2 i) = if classOf (prevRep 11) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 11) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 11) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_11_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 11) (colBlock 3 i) = if classOf (prevRep 11) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 11) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 11) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_12_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 12) (colBlock 0 i) = if classOf (prevRep 12) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 12) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 12) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_12_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 12) (colBlock 1 i) = if classOf (prevRep 12) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 12) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 12) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_12_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 12) (colBlock 2 i) = if classOf (prevRep 12) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 12) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 12) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_12_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 12) (colBlock 3 i) = if classOf (prevRep 12) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 12) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 12) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_13_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 13) (colBlock 0 i) = if classOf (prevRep 13) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 13) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 13) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_13_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 13) (colBlock 1 i) = if classOf (prevRep 13) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 13) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 13) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_13_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 13) (colBlock 2 i) = if classOf (prevRep 13) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 13) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 13) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_13_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 13) (colBlock 3 i) = if classOf (prevRep 13) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 13) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 13) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_14_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 14) (colBlock 0 i) = if classOf (prevRep 14) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 14) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 14) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_14_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 14) (colBlock 1 i) = if classOf (prevRep 14) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 14) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 14) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_14_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 14) (colBlock 2 i) = if classOf (prevRep 14) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 14) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 14) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_14_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 14) (colBlock 3 i) = if classOf (prevRep 14) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 14) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 14) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_15_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 15) (colBlock 0 i) = if classOf (prevRep 15) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 15) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 15) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_15_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 15) (colBlock 1 i) = if classOf (prevRep 15) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 15) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 15) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_15_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 15) (colBlock 2 i) = if classOf (prevRep 15) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 15) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 15) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_15_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 15) (colBlock 3 i) = if classOf (prevRep 15) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 15) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 15) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_16_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 16) (colBlock 0 i) = if classOf (prevRep 16) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 16) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 16) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_16_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 16) (colBlock 1 i) = if classOf (prevRep 16) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 16) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 16) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_16_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 16) (colBlock 2 i) = if classOf (prevRep 16) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 16) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 16) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_16_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 16) (colBlock 3 i) = if classOf (prevRep 16) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 16) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 16) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_17_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 17) (colBlock 0 i) = if classOf (prevRep 17) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 17) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 17) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_17_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 17) (colBlock 1 i) = if classOf (prevRep 17) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 17) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 17) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_17_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 17) (colBlock 2 i) = if classOf (prevRep 17) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 17) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 17) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_17_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 17) (colBlock 3 i) = if classOf (prevRep 17) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 17) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 17) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_18_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 18) (colBlock 0 i) = if classOf (prevRep 18) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 18) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 18) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_18_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 18) (colBlock 1 i) = if classOf (prevRep 18) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 18) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 18) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_18_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 18) (colBlock 2 i) = if classOf (prevRep 18) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 18) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 18) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_18_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 18) (colBlock 3 i) = if classOf (prevRep 18) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 18) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 18) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_19_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 19) (colBlock 0 i) = if classOf (prevRep 19) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 19) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 19) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_19_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 19) (colBlock 1 i) = if classOf (prevRep 19) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 19) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 19) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_19_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 19) (colBlock 2 i) = if classOf (prevRep 19) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 19) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 19) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_19_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 19) (colBlock 3 i) = if classOf (prevRep 19) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 19) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 19) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_20_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 20) (colBlock 0 i) = if classOf (prevRep 20) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 20) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 20) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_20_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 20) (colBlock 1 i) = if classOf (prevRep 20) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 20) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 20) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_20_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 20) (colBlock 2 i) = if classOf (prevRep 20) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 20) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 20) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_20_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 20) (colBlock 3 i) = if classOf (prevRep 20) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 20) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 20) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_21_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 21) (colBlock 0 i) = if classOf (prevRep 21) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 21) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 21) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_21_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 21) (colBlock 1 i) = if classOf (prevRep 21) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 21) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 21) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_21_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 21) (colBlock 2 i) = if classOf (prevRep 21) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 21) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 21) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_21_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 21) (colBlock 3 i) = if classOf (prevRep 21) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 21) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 21) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_22_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 22) (colBlock 0 i) = if classOf (prevRep 22) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 22) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 22) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_22_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 22) (colBlock 1 i) = if classOf (prevRep 22) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 22) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 22) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_22_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 22) (colBlock 2 i) = if classOf (prevRep 22) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 22) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 22) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_22_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 22) (colBlock 3 i) = if classOf (prevRep 22) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 22) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 22) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_23_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 23) (colBlock 0 i) = if classOf (prevRep 23) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 23) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 23) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_23_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 23) (colBlock 1 i) = if classOf (prevRep 23) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 23) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 23) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_23_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 23) (colBlock 2 i) = if classOf (prevRep 23) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 23) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 23) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_23_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 23) (colBlock 3 i) = if classOf (prevRep 23) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 23) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 23) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_24_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 24) (colBlock 0 i) = if classOf (prevRep 24) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 24) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 24) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_24_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 24) (colBlock 1 i) = if classOf (prevRep 24) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 24) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 24) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_24_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 24) (colBlock 2 i) = if classOf (prevRep 24) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 24) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 24) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_24_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 24) (colBlock 3 i) = if classOf (prevRep 24) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 24) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 24) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_25_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 25) (colBlock 0 i) = if classOf (prevRep 25) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 25) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 25) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_25_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 25) (colBlock 1 i) = if classOf (prevRep 25) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 25) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 25) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_25_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 25) (colBlock 2 i) = if classOf (prevRep 25) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 25) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 25) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_25_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 25) (colBlock 3 i) = if classOf (prevRep 25) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 25) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 25) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_26_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 26) (colBlock 0 i) = if classOf (prevRep 26) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 26) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 26) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_26_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 26) (colBlock 1 i) = if classOf (prevRep 26) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 26) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 26) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_26_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 26) (colBlock 2 i) = if classOf (prevRep 26) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 26) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 26) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_26_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 26) (colBlock 3 i) = if classOf (prevRep 26) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 26) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 26) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_27_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 27) (colBlock 0 i) = if classOf (prevRep 27) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 27) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 27) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_27_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 27) (colBlock 1 i) = if classOf (prevRep 27) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 27) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 27) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_27_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 27) (colBlock 2 i) = if classOf (prevRep 27) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 27) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 27) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_27_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 27) (colBlock 3 i) = if classOf (prevRep 27) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 27) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 27) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_28_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 28) (colBlock 0 i) = if classOf (prevRep 28) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 28) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 28) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_28_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 28) (colBlock 1 i) = if classOf (prevRep 28) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 28) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 28) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_28_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 28) (colBlock 2 i) = if classOf (prevRep 28) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 28) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 28) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_28_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 28) (colBlock 3 i) = if classOf (prevRep 28) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 28) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 28) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_29_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 29) (colBlock 0 i) = if classOf (prevRep 29) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 29) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 29) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_29_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 29) (colBlock 1 i) = if classOf (prevRep 29) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 29) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 29) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_29_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 29) (colBlock 2 i) = if classOf (prevRep 29) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 29) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 29) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_29_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 29) (colBlock 3 i) = if classOf (prevRep 29) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 29) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 29) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_30_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 30) (colBlock 0 i) = if classOf (prevRep 30) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 30) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 30) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_30_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 30) (colBlock 1 i) = if classOf (prevRep 30) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 30) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 30) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_30_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 30) (colBlock 2 i) = if classOf (prevRep 30) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 30) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 30) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_30_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 30) (colBlock 3 i) = if classOf (prevRep 30) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 30) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 30) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_31_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 31) (colBlock 0 i) = if classOf (prevRep 31) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 31) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 31) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_31_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 31) (colBlock 1 i) = if classOf (prevRep 31) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 31) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 31) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_31_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 31) (colBlock 2 i) = if classOf (prevRep 31) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 31) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 31) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_31_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 31) (colBlock 3 i) = if classOf (prevRep 31) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 31) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 31) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_32_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 32) (colBlock 0 i) = if classOf (prevRep 32) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 32) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 32) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_32_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 32) (colBlock 1 i) = if classOf (prevRep 32) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 32) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 32) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_32_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 32) (colBlock 2 i) = if classOf (prevRep 32) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 32) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 32) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_32_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 32) (colBlock 3 i) = if classOf (prevRep 32) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 32) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 32) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_33_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 33) (colBlock 0 i) = if classOf (prevRep 33) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 33) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 33) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_33_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 33) (colBlock 1 i) = if classOf (prevRep 33) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 33) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 33) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_33_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 33) (colBlock 2 i) = if classOf (prevRep 33) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 33) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 33) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_33_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 33) (colBlock 3 i) = if classOf (prevRep 33) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 33) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 33) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_34_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 34) (colBlock 0 i) = if classOf (prevRep 34) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 34) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 34) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_34_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 34) (colBlock 1 i) = if classOf (prevRep 34) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 34) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 34) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_34_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 34) (colBlock 2 i) = if classOf (prevRep 34) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 34) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 34) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_34_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 34) (colBlock 3 i) = if classOf (prevRep 34) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 34) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 34) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_35_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 35) (colBlock 0 i) = if classOf (prevRep 35) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 35) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 35) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_35_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 35) (colBlock 1 i) = if classOf (prevRep 35) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 35) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 35) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_35_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 35) (colBlock 2 i) = if classOf (prevRep 35) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 35) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 35) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_35_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 35) (colBlock 3 i) = if classOf (prevRep 35) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 35) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 35) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_36_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 36) (colBlock 0 i) = if classOf (prevRep 36) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 36) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 36) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_36_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 36) (colBlock 1 i) = if classOf (prevRep 36) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 36) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 36) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_36_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 36) (colBlock 2 i) = if classOf (prevRep 36) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 36) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 36) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_36_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 36) (colBlock 3 i) = if classOf (prevRep 36) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 36) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 36) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_37_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 37) (colBlock 0 i) = if classOf (prevRep 37) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 37) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 37) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_37_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 37) (colBlock 1 i) = if classOf (prevRep 37) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 37) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 37) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_37_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 37) (colBlock 2 i) = if classOf (prevRep 37) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 37) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 37) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_37_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 37) (colBlock 3 i) = if classOf (prevRep 37) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 37) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 37) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_38_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 38) (colBlock 0 i) = if classOf (prevRep 38) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 38) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 38) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_38_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 38) (colBlock 1 i) = if classOf (prevRep 38) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 38) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 38) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_38_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 38) (colBlock 2 i) = if classOf (prevRep 38) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 38) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 38) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_38_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 38) (colBlock 3 i) = if classOf (prevRep 38) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 38) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 38) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_39_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 39) (colBlock 0 i) = if classOf (prevRep 39) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 39) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 39) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_39_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 39) (colBlock 1 i) = if classOf (prevRep 39) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 39) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 39) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_39_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 39) (colBlock 2 i) = if classOf (prevRep 39) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 39) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 39) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_39_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 39) (colBlock 3 i) = if classOf (prevRep 39) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 39) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 39) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_40_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 40) (colBlock 0 i) = if classOf (prevRep 40) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 40) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 40) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_40_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 40) (colBlock 1 i) = if classOf (prevRep 40) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 40) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 40) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_40_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 40) (colBlock 2 i) = if classOf (prevRep 40) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 40) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 40) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_40_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 40) (colBlock 3 i) = if classOf (prevRep 40) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 40) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 40) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_41_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 41) (colBlock 0 i) = if classOf (prevRep 41) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 41) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 41) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_41_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 41) (colBlock 1 i) = if classOf (prevRep 41) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 41) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 41) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_41_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 41) (colBlock 2 i) = if classOf (prevRep 41) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 41) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 41) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_41_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 41) (colBlock 3 i) = if classOf (prevRep 41) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 41) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 41) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_42_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 42) (colBlock 0 i) = if classOf (prevRep 42) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 42) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 42) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_42_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 42) (colBlock 1 i) = if classOf (prevRep 42) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 42) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 42) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_42_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 42) (colBlock 2 i) = if classOf (prevRep 42) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 42) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 42) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_42_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 42) (colBlock 3 i) = if classOf (prevRep 42) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 42) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 42) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_43_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 43) (colBlock 0 i) = if classOf (prevRep 43) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 43) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 43) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_43_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 43) (colBlock 1 i) = if classOf (prevRep 43) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 43) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 43) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_43_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 43) (colBlock 2 i) = if classOf (prevRep 43) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 43) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 43) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_43_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 43) (colBlock 3 i) = if classOf (prevRep 43) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 43) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 43) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_44_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 44) (colBlock 0 i) = if classOf (prevRep 44) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 44) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 44) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_44_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 44) (colBlock 1 i) = if classOf (prevRep 44) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 44) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 44) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_44_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 44) (colBlock 2 i) = if classOf (prevRep 44) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 44) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 44) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_44_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 44) (colBlock 3 i) = if classOf (prevRep 44) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 44) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 44) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_45_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 45) (colBlock 0 i) = if classOf (prevRep 45) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 45) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 45) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_45_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 45) (colBlock 1 i) = if classOf (prevRep 45) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 45) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 45) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_45_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 45) (colBlock 2 i) = if classOf (prevRep 45) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 45) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 45) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_45_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 45) (colBlock 3 i) = if classOf (prevRep 45) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 45) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 45) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_46_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 46) (colBlock 0 i) = if classOf (prevRep 46) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 46) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 46) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_46_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 46) (colBlock 1 i) = if classOf (prevRep 46) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 46) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 46) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_46_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 46) (colBlock 2 i) = if classOf (prevRep 46) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 46) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 46) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_46_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 46) (colBlock 3 i) = if classOf (prevRep 46) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 46) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 46) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_47_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 47) (colBlock 0 i) = if classOf (prevRep 47) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 47) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 47) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_47_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 47) (colBlock 1 i) = if classOf (prevRep 47) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 47) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 47) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_47_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 47) (colBlock 2 i) = if classOf (prevRep 47) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 47) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 47) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_47_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 47) (colBlock 3 i) = if classOf (prevRep 47) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 47) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 47) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_48_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 48) (colBlock 0 i) = if classOf (prevRep 48) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 48) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 48) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_48_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 48) (colBlock 1 i) = if classOf (prevRep 48) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 48) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 48) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_48_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 48) (colBlock 2 i) = if classOf (prevRep 48) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 48) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 48) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_48_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 48) (colBlock 3 i) = if classOf (prevRep 48) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 48) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 48) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_49_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 49) (colBlock 0 i) = if classOf (prevRep 49) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 49) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 49) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_49_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 49) (colBlock 1 i) = if classOf (prevRep 49) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 49) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 49) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_49_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 49) (colBlock 2 i) = if classOf (prevRep 49) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 49) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 49) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_49_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 49) (colBlock 3 i) = if classOf (prevRep 49) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 49) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 49) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_50_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 50) (colBlock 0 i) = if classOf (prevRep 50) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 50) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 50) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_50_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 50) (colBlock 1 i) = if classOf (prevRep 50) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 50) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 50) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_50_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 50) (colBlock 2 i) = if classOf (prevRep 50) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 50) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 50) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_50_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 50) (colBlock 3 i) = if classOf (prevRep 50) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 50) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 50) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_51_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 51) (colBlock 0 i) = if classOf (prevRep 51) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 51) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 51) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_51_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 51) (colBlock 1 i) = if classOf (prevRep 51) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 51) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 51) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_51_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 51) (colBlock 2 i) = if classOf (prevRep 51) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 51) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 51) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_51_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 51) (colBlock 3 i) = if classOf (prevRep 51) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 51) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 51) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_52_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 52) (colBlock 0 i) = if classOf (prevRep 52) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 52) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 52) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_52_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 52) (colBlock 1 i) = if classOf (prevRep 52) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 52) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 52) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_52_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 52) (colBlock 2 i) = if classOf (prevRep 52) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 52) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 52) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_52_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 52) (colBlock 3 i) = if classOf (prevRep 52) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 52) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 52) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_53_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 53) (colBlock 0 i) = if classOf (prevRep 53) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 53) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 53) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_53_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 53) (colBlock 1 i) = if classOf (prevRep 53) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 53) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 53) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_53_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 53) (colBlock 2 i) = if classOf (prevRep 53) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 53) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 53) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_53_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 53) (colBlock 3 i) = if classOf (prevRep 53) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 53) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 53) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_54_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 54) (colBlock 0 i) = if classOf (prevRep 54) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 54) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 54) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_54_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 54) (colBlock 1 i) = if classOf (prevRep 54) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 54) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 54) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_54_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 54) (colBlock 2 i) = if classOf (prevRep 54) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 54) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 54) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_54_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 54) (colBlock 3 i) = if classOf (prevRep 54) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 54) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 54) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_55_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 55) (colBlock 0 i) = if classOf (prevRep 55) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 55) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 55) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_55_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 55) (colBlock 1 i) = if classOf (prevRep 55) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 55) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 55) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_55_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 55) (colBlock 2 i) = if classOf (prevRep 55) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 55) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 55) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_55_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 55) (colBlock 3 i) = if classOf (prevRep 55) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 55) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 55) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_56_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 56) (colBlock 0 i) = if classOf (prevRep 56) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 56) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 56) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_56_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 56) (colBlock 1 i) = if classOf (prevRep 56) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 56) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 56) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_56_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 56) (colBlock 2 i) = if classOf (prevRep 56) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 56) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 56) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_56_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 56) (colBlock 3 i) = if classOf (prevRep 56) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 56) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 56) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_57_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 57) (colBlock 0 i) = if classOf (prevRep 57) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 57) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 57) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_57_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 57) (colBlock 1 i) = if classOf (prevRep 57) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 57) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 57) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_57_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 57) (colBlock 2 i) = if classOf (prevRep 57) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 57) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 57) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_57_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 57) (colBlock 3 i) = if classOf (prevRep 57) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 57) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 57) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_58_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 58) (colBlock 0 i) = if classOf (prevRep 58) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 58) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 58) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_58_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 58) (colBlock 1 i) = if classOf (prevRep 58) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 58) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 58) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_58_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 58) (colBlock 2 i) = if classOf (prevRep 58) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 58) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 58) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_58_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 58) (colBlock 3 i) = if classOf (prevRep 58) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 58) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 58) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_59_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 59) (colBlock 0 i) = if classOf (prevRep 59) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 59) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 59) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_59_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 59) (colBlock 1 i) = if classOf (prevRep 59) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 59) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 59) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_59_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 59) (colBlock 2 i) = if classOf (prevRep 59) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 59) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 59) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_59_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 59) (colBlock 3 i) = if classOf (prevRep 59) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 59) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 59) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_60_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 60) (colBlock 0 i) = if classOf (prevRep 60) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 60) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 60) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_60_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 60) (colBlock 1 i) = if classOf (prevRep 60) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 60) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 60) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_60_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 60) (colBlock 2 i) = if classOf (prevRep 60) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 60) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 60) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_60_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 60) (colBlock 3 i) = if classOf (prevRep 60) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 60) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 60) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_61_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 61) (colBlock 0 i) = if classOf (prevRep 61) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 61) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 61) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_61_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 61) (colBlock 1 i) = if classOf (prevRep 61) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 61) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 61) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_61_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 61) (colBlock 2 i) = if classOf (prevRep 61) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 61) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 61) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_61_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 61) (colBlock 3 i) = if classOf (prevRep 61) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 61) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 61) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_62_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 62) (colBlock 0 i) = if classOf (prevRep 62) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 62) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 62) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_62_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 62) (colBlock 1 i) = if classOf (prevRep 62) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 62) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 62) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_62_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 62) (colBlock 2 i) = if classOf (prevRep 62) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 62) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 62) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_62_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 62) (colBlock 3 i) = if classOf (prevRep 62) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 62) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 62) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_63_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 63) (colBlock 0 i) = if classOf (prevRep 63) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 63) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 63) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_63_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 63) (colBlock 1 i) = if classOf (prevRep 63) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 63) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 63) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_63_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 63) (colBlock 2 i) = if classOf (prevRep 63) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 63) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 63) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_63_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 63) (colBlock 3 i) = if classOf (prevRep 63) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 63) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 63) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_64_0 : ∀ i : Fin 16,
    (W TT 0 (prevRep 64) (colBlock 0 i) = if classOf (prevRep 64) (colBlock 0 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 64) (colBlock 0 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 64) (colBlock 0 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_64_1 : ∀ i : Fin 16,
    (W TT 0 (prevRep 64) (colBlock 1 i) = if classOf (prevRep 64) (colBlock 1 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 64) (colBlock 1 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 64) (colBlock 1 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_64_2 : ∀ i : Fin 16,
    (W TT 0 (prevRep 64) (colBlock 2 i) = if classOf (prevRep 64) (colBlock 2 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 64) (colBlock 2 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 64) (colBlock 2 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxRecDepth 3000 in
def rowCert_64_3 : ∀ i : Fin 16,
    (W TT 0 (prevRep 64) (colBlock 3 i) = if classOf (prevRep 64) (colBlock 3 i) = 0 then 0 else 1) ∧
    (actualLive (prevRep 64) (colBlock 3 i)).mergeSort (fun a b => a ≤ b) =
      qChildren (classOf (prevRep 64) (colBlock 3 i)) := by
  simp only [List.mergeSort_eq_insertionSort]
  decide +kernel

set_option maxHeartbeats 800000 in
theorem rowCert (p : Option Col) (c : Col) :
    (W TT 0 p c = if classOf p c = 0 then 0 else 1) ∧
    (actualLive p c).mergeSort (fun a b => a ≤ b) = qChildren (classOf p c) := by
  obtain ⟨k,rfl⟩ := prevRep_surjective p
  obtain ⟨b,i,rfl⟩ := colBlock_surjective c
  fin_cases k <;> fin_cases b
  · exact rowCert_0_0 i
  · exact rowCert_0_1 i
  · exact rowCert_0_2 i
  · exact rowCert_0_3 i
  · exact rowCert_1_0 i
  · exact rowCert_1_1 i
  · exact rowCert_1_2 i
  · exact rowCert_1_3 i
  · exact rowCert_2_0 i
  · exact rowCert_2_1 i
  · exact rowCert_2_2 i
  · exact rowCert_2_3 i
  · exact rowCert_3_0 i
  · exact rowCert_3_1 i
  · exact rowCert_3_2 i
  · exact rowCert_3_3 i
  · exact rowCert_4_0 i
  · exact rowCert_4_1 i
  · exact rowCert_4_2 i
  · exact rowCert_4_3 i
  · exact rowCert_5_0 i
  · exact rowCert_5_1 i
  · exact rowCert_5_2 i
  · exact rowCert_5_3 i
  · exact rowCert_6_0 i
  · exact rowCert_6_1 i
  · exact rowCert_6_2 i
  · exact rowCert_6_3 i
  · exact rowCert_7_0 i
  · exact rowCert_7_1 i
  · exact rowCert_7_2 i
  · exact rowCert_7_3 i
  · exact rowCert_8_0 i
  · exact rowCert_8_1 i
  · exact rowCert_8_2 i
  · exact rowCert_8_3 i
  · exact rowCert_9_0 i
  · exact rowCert_9_1 i
  · exact rowCert_9_2 i
  · exact rowCert_9_3 i
  · exact rowCert_10_0 i
  · exact rowCert_10_1 i
  · exact rowCert_10_2 i
  · exact rowCert_10_3 i
  · exact rowCert_11_0 i
  · exact rowCert_11_1 i
  · exact rowCert_11_2 i
  · exact rowCert_11_3 i
  · exact rowCert_12_0 i
  · exact rowCert_12_1 i
  · exact rowCert_12_2 i
  · exact rowCert_12_3 i
  · exact rowCert_13_0 i
  · exact rowCert_13_1 i
  · exact rowCert_13_2 i
  · exact rowCert_13_3 i
  · exact rowCert_14_0 i
  · exact rowCert_14_1 i
  · exact rowCert_14_2 i
  · exact rowCert_14_3 i
  · exact rowCert_15_0 i
  · exact rowCert_15_1 i
  · exact rowCert_15_2 i
  · exact rowCert_15_3 i
  · exact rowCert_16_0 i
  · exact rowCert_16_1 i
  · exact rowCert_16_2 i
  · exact rowCert_16_3 i
  · exact rowCert_17_0 i
  · exact rowCert_17_1 i
  · exact rowCert_17_2 i
  · exact rowCert_17_3 i
  · exact rowCert_18_0 i
  · exact rowCert_18_1 i
  · exact rowCert_18_2 i
  · exact rowCert_18_3 i
  · exact rowCert_19_0 i
  · exact rowCert_19_1 i
  · exact rowCert_19_2 i
  · exact rowCert_19_3 i
  · exact rowCert_20_0 i
  · exact rowCert_20_1 i
  · exact rowCert_20_2 i
  · exact rowCert_20_3 i
  · exact rowCert_21_0 i
  · exact rowCert_21_1 i
  · exact rowCert_21_2 i
  · exact rowCert_21_3 i
  · exact rowCert_22_0 i
  · exact rowCert_22_1 i
  · exact rowCert_22_2 i
  · exact rowCert_22_3 i
  · exact rowCert_23_0 i
  · exact rowCert_23_1 i
  · exact rowCert_23_2 i
  · exact rowCert_23_3 i
  · exact rowCert_24_0 i
  · exact rowCert_24_1 i
  · exact rowCert_24_2 i
  · exact rowCert_24_3 i
  · exact rowCert_25_0 i
  · exact rowCert_25_1 i
  · exact rowCert_25_2 i
  · exact rowCert_25_3 i
  · exact rowCert_26_0 i
  · exact rowCert_26_1 i
  · exact rowCert_26_2 i
  · exact rowCert_26_3 i
  · exact rowCert_27_0 i
  · exact rowCert_27_1 i
  · exact rowCert_27_2 i
  · exact rowCert_27_3 i
  · exact rowCert_28_0 i
  · exact rowCert_28_1 i
  · exact rowCert_28_2 i
  · exact rowCert_28_3 i
  · exact rowCert_29_0 i
  · exact rowCert_29_1 i
  · exact rowCert_29_2 i
  · exact rowCert_29_3 i
  · exact rowCert_30_0 i
  · exact rowCert_30_1 i
  · exact rowCert_30_2 i
  · exact rowCert_30_3 i
  · exact rowCert_31_0 i
  · exact rowCert_31_1 i
  · exact rowCert_31_2 i
  · exact rowCert_31_3 i
  · exact rowCert_32_0 i
  · exact rowCert_32_1 i
  · exact rowCert_32_2 i
  · exact rowCert_32_3 i
  · exact rowCert_33_0 i
  · exact rowCert_33_1 i
  · exact rowCert_33_2 i
  · exact rowCert_33_3 i
  · exact rowCert_34_0 i
  · exact rowCert_34_1 i
  · exact rowCert_34_2 i
  · exact rowCert_34_3 i
  · exact rowCert_35_0 i
  · exact rowCert_35_1 i
  · exact rowCert_35_2 i
  · exact rowCert_35_3 i
  · exact rowCert_36_0 i
  · exact rowCert_36_1 i
  · exact rowCert_36_2 i
  · exact rowCert_36_3 i
  · exact rowCert_37_0 i
  · exact rowCert_37_1 i
  · exact rowCert_37_2 i
  · exact rowCert_37_3 i
  · exact rowCert_38_0 i
  · exact rowCert_38_1 i
  · exact rowCert_38_2 i
  · exact rowCert_38_3 i
  · exact rowCert_39_0 i
  · exact rowCert_39_1 i
  · exact rowCert_39_2 i
  · exact rowCert_39_3 i
  · exact rowCert_40_0 i
  · exact rowCert_40_1 i
  · exact rowCert_40_2 i
  · exact rowCert_40_3 i
  · exact rowCert_41_0 i
  · exact rowCert_41_1 i
  · exact rowCert_41_2 i
  · exact rowCert_41_3 i
  · exact rowCert_42_0 i
  · exact rowCert_42_1 i
  · exact rowCert_42_2 i
  · exact rowCert_42_3 i
  · exact rowCert_43_0 i
  · exact rowCert_43_1 i
  · exact rowCert_43_2 i
  · exact rowCert_43_3 i
  · exact rowCert_44_0 i
  · exact rowCert_44_1 i
  · exact rowCert_44_2 i
  · exact rowCert_44_3 i
  · exact rowCert_45_0 i
  · exact rowCert_45_1 i
  · exact rowCert_45_2 i
  · exact rowCert_45_3 i
  · exact rowCert_46_0 i
  · exact rowCert_46_1 i
  · exact rowCert_46_2 i
  · exact rowCert_46_3 i
  · exact rowCert_47_0 i
  · exact rowCert_47_1 i
  · exact rowCert_47_2 i
  · exact rowCert_47_3 i
  · exact rowCert_48_0 i
  · exact rowCert_48_1 i
  · exact rowCert_48_2 i
  · exact rowCert_48_3 i
  · exact rowCert_49_0 i
  · exact rowCert_49_1 i
  · exact rowCert_49_2 i
  · exact rowCert_49_3 i
  · exact rowCert_50_0 i
  · exact rowCert_50_1 i
  · exact rowCert_50_2 i
  · exact rowCert_50_3 i
  · exact rowCert_51_0 i
  · exact rowCert_51_1 i
  · exact rowCert_51_2 i
  · exact rowCert_51_3 i
  · exact rowCert_52_0 i
  · exact rowCert_52_1 i
  · exact rowCert_52_2 i
  · exact rowCert_52_3 i
  · exact rowCert_53_0 i
  · exact rowCert_53_1 i
  · exact rowCert_53_2 i
  · exact rowCert_53_3 i
  · exact rowCert_54_0 i
  · exact rowCert_54_1 i
  · exact rowCert_54_2 i
  · exact rowCert_54_3 i
  · exact rowCert_55_0 i
  · exact rowCert_55_1 i
  · exact rowCert_55_2 i
  · exact rowCert_55_3 i
  · exact rowCert_56_0 i
  · exact rowCert_56_1 i
  · exact rowCert_56_2 i
  · exact rowCert_56_3 i
  · exact rowCert_57_0 i
  · exact rowCert_57_1 i
  · exact rowCert_57_2 i
  · exact rowCert_57_3 i
  · exact rowCert_58_0 i
  · exact rowCert_58_1 i
  · exact rowCert_58_2 i
  · exact rowCert_58_3 i
  · exact rowCert_59_0 i
  · exact rowCert_59_1 i
  · exact rowCert_59_2 i
  · exact rowCert_59_3 i
  · exact rowCert_60_0 i
  · exact rowCert_60_1 i
  · exact rowCert_60_2 i
  · exact rowCert_60_3 i
  · exact rowCert_61_0 i
  · exact rowCert_61_1 i
  · exact rowCert_61_2 i
  · exact rowCert_61_3 i
  · exact rowCert_62_0 i
  · exact rowCert_62_1 i
  · exact rowCert_62_2 i
  · exact rowCert_62_3 i
  · exact rowCert_63_0 i
  · exact rowCert_63_1 i
  · exact rowCert_63_2 i
  · exact rowCert_63_3 i
  · exact rowCert_64_0 i
  · exact rowCert_64_1 i
  · exact rowCert_64_2 i
  · exact rowCert_64_3 i

theorem base_class (p : Option Col) (c : Col) :
    W TT 0 p c = if classOf p c = 0 then 0 else 1 := (rowCert p c).1

theorem actualLive_sorted (p : Option Col) (c : Col) :
    (actualLive p c).mergeSort (fun a b => a ≤ b) = qChildren (classOf p c) := (rowCert p c).2

end OMA.S_oeis_a208641

-- Component: A208641Lumping

namespace A208641Lumping
open Finset

private theorem sum_filter_map {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum =
      (l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

/-- A sorted finite class certificate transports every sum vanishing on the discarded class. -/
theorem sum_by_classes {α : Type} [Fintype α] {N : ℕ}
    (rep : Fin N → α) (hrep : Function.Bijective rep)
    (ok : α → Bool) (cls : α → ℕ) (children : List ℕ)
    (hc : (((List.ofFn rep).filter (fun d => ok d && cls d != 0)).map cls).mergeSort
      (fun a b => a ≤ b) = children)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ d : α, if ok d = true then f (cls d) else 0) = (children.map f).sum := by
  have he (d : α) :
      (if ok d && cls d != 0 then f (cls d) else 0) =
        (if ok d = true then f (cls d) else 0) := by
    by_cases h : ok d = true <;> by_cases hz : cls d = 0 <;> simp [h, hz, hf]
  calc
    _ = ((List.ofFn rep).map (fun d => if ok d = true then f (cls d) else 0)).sum := by
      simp only [List.map_ofFn, List.sum_ofFn]
      exact (hrep.sum_comp _).symm
    _ = (((List.ofFn rep).filter (fun d => ok d && cls d != 0)).map
        (fun d => f (cls d))).sum := by rw [sum_filter_map]; simp only [he]
    _ = ((((List.ofFn rep).filter (fun d => ok d && cls d != 0)).map cls).map f).sum := by
      rw [List.map_map]
      rfl
    _ = (((((List.ofFn rep).filter (fun d => ok d && cls d != 0)).map cls).mergeSort
        (fun a b => a ≤ b)).map f).sum := by
      exact ((List.mergeSort_perm _ _).map f).sum_eq.symm
    _ = _ := by rw [hc]

def count (base : ℕ → ℕ) (children : ℕ → List ℕ) : ℕ → ℕ → ℕ
  | 0, s => base s
  | n + 1, s => ((children s).map (count base children n)).sum

theorem count_zero (base : ℕ → ℕ) (children : ℕ → List ℕ)
    (hb : base 0 = 0) (hc : children 0 = []) (n : ℕ) : count base children n 0 = 0 := by
  cases n <;> simp [count, hb, hc]

theorem count_lumped {α : Type} [Fintype α] [DecidableEq α]
    (T : Option α → α → Option α → Bool) (cls : Option α → α → ℕ)
    (base : ℕ → ℕ) (children : ℕ → List ℕ)
    (hb0 : base 0 = 0) (hc0 : children 0 = [])
    (hbase : ∀ p c, OMA.S_oeis_a208641.W T 0 p c = base (cls p c))
    (hstep : ∀ (f : ℕ → ℕ), f 0 = 0 → ∀ p c,
      (∑ d : α, if T p c (some d) = true then f (cls (some c) d) else 0) =
        ((children (cls p c)).map f).sum) :
    ∀ n p c, OMA.S_oeis_a208641.W T n p c = count base children n (cls p c) := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    intro p c
    simp only [OMA.S_oeis_a208641.W, ih, count]
    exact hstep _ (count_zero base children hb0 hc0 n) p c

end A208641Lumping

-- Component: A208641Vectors

namespace OMA.S_oeis_a208641
open Finset

/-- Counts in the certified forty-five-class transfer system. -/
def qCount : ℕ → ℕ → ℕ :=
  A208641Lumping.count (fun i => if i = 0 then 0 else 1) qChildren

theorem qCount_zero (n : ℕ) : qCount n 0 = 0 :=
  A208641Lumping.count_zero _ _ rfl qChildren_zero n

/-- Literal backward vectors; the kernel verifies every transition below. -/
def qVector (n i : ℕ) : ℕ :=
  match n with
  | 0 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 1) else 1) else 1) else 1) else 1)
  | 1 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 2) else 4) else (if i < 8 then (if i < 6 then 3 else 6) else (if i < 9 then 4 else (if i < 10 then 8 else 4)))) else (if i < 16 then (if i < 13 then 4 else (if i < 14 then 6 else (if i < 15 then 9 else 6))) else (if i < 19 then (if i < 17 then 8 else (if i < 18 then 6 else 8)) else (if i < 20 then 6 else 8)))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 8 else 12) else (if i < 25 then 6 else (if i < 26 then 10 else 12))) else (if i < 30 then (if i < 28 then 8 else (if i < 29 then 8 else 5)) else (if i < 31 then 8 else (if i < 32 then 8 else 4)))) else (if i < 39 then (if i < 36 then (if i < 34 then 12 else (if i < 35 then 7 else 6)) else (if i < 37 then 10 else (if i < 38 then 9 else 12))) else (if i < 42 then (if i < 40 then 6 else (if i < 41 then 12 else 9)) else (if i < 43 then 6 else (if i < 44 then 6 else 8))))))
  | 2 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 4) else (if i < 3 then 8 else 12)) else (if i < 8 then (if i < 6 then 7 else (if i < 7 then 14 else 21)) else (if i < 9 then 10 else (if i < 10 then 20 else 12)))) else (if i < 16 then (if i < 13 then 12 else (if i < 14 then 24 else (if i < 15 then 21 else 24))) else (if i < 19 then (if i < 17 then 16 else (if i < 18 then 12 else 40)) else (if i < 20 then 24 else (if i < 21 then 20 else 32))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 28 else 44) else (if i < 25 then 18 else (if i < 26 then 40 else 48))) else (if i < 30 then (if i < 28 then 26 else (if i < 29 then 30 else 16)) else (if i < 31 then 26 else (if i < 32 then 33 else 11)))) else (if i < 39 then (if i < 36 then (if i < 34 then 45 else (if i < 35 then 29 else 22)) else (if i < 37 then 37 else (if i < 38 then 30 else 44))) else (if i < 42 then (if i < 40 then 17 else (if i < 41 then 46 else 42)) else (if i < 43 then 21 else (if i < 44 then 21 else 22))))))
  | 3 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 8) else (if i < 3 then 16 else (if i < 4 then 24 else 32))) else (if i < 8 then (if i < 6 then 15 else (if i < 7 then 30 else 45)) else (if i < 9 then 22 else (if i < 10 then 44 else 28)))) else (if i < 16 then (if i < 13 then 32 else (if i < 14 then 48 else (if i < 15 then 45 else 80))) else (if i < 19 then (if i < 17 then 32 else (if i < 18 then 24 else 120)) else (if i < 20 then 64 else (if i < 21 then 40 else 88))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 76 else 118) else (if i < 25 then 44 else (if i < 26 then 120 else 132))) else (if i < 30 then (if i < 28 then 64 else (if i < 29 then 80 else 42)) else (if i < 31 then 67 else (if i < 32 then 89 else 26)))) else (if i < 39 then (if i < 36 then (if i < 34 then 127 else (if i < 35 then 93 else 64)) else (if i < 37 then 105 else (if i < 38 then 78 else 115))) else (if i < 42 then (if i < 40 then 40 else (if i < 41 then 132 else 118)) else (if i < 43 then 52 else (if i < 44 then 60 else 52))))))
  | 4 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 16) else (if i < 3 then 32 else (if i < 4 then 48 else 64))) else (if i < 8 then (if i < 6 then 31 else (if i < 7 then 62 else 93)) else (if i < 9 then 46 else (if i < 10 then 92 else 60)))) else (if i < 16 then (if i < 13 then (if i < 12 then 72 else 80) else (if i < 14 then 96 else (if i < 15 then 93 else 200))) else (if i < 19 then (if i < 17 then 64 else (if i < 18 then 48 else 300)) else (if i < 20 then 148 else (if i < 21 then 80 else 204))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 182 else 278) else (if i < 25 then 98 else (if i < 26 then 310 else 314))) else (if i < 30 then (if i < 28 then 142 else (if i < 29 then 182 else 99)) else (if i < 31 then 155 else (if i < 32 then 208 else 57)))) else (if i < 39 then (if i < 36 then (if i < 34 then 313 else (if i < 35 then 256 else 163)) else (if i < 37 then 261 else (if i < 38 then 181 else 265))) else (if i < 42 then (if i < 40 then 87 else (if i < 41 then 329 else 281)) else (if i < 43 then 115 else (if i < 44 then 139 else 114))))))
  | 5 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 32) else (if i < 3 then 64 else (if i < 4 then 96 else 128))) else (if i < 8 then (if i < 6 then 63 else (if i < 7 then 126 else 189)) else (if i < 9 then 94 else (if i < 10 then 188 else 124)))) else (if i < 16 then (if i < 13 then (if i < 12 then 152 else 176) else (if i < 14 then 192 else (if i < 15 then 189 else 448))) else (if i < 19 then (if i < 17 then 128 else (if i < 18 then 96 else 684)) else (if i < 20 then 320 else (if i < 21 then 160 else 440))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 406 else 612) else (if i < 25 then 208 else (if i < 26 then 732 else 694))) else (if i < 30 then (if i < 28 then 300 else (if i < 29 then 388 else 219)) else (if i < 31 then 338 else (if i < 32 then 454 else 120)))) else (if i < 39 then (if i < 36 then (if i < 34 then 714 else (if i < 35 then 638 else 382)) else (if i < 37 then 600 else (if i < 38 then 395 else 574))) else (if i < 42 then (if i < 40 then 182 else (if i < 41 then 756 else 619)) else (if i < 43 then 242 else (if i < 44 then 298 else 240))))))
  | 6 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 64) else (if i < 3 then 128 else (if i < 4 then 192 else 256))) else (if i < 8 then (if i < 6 then 127 else (if i < 7 then 254 else 381)) else (if i < 9 then 190 else (if i < 10 then 380 else 252)))) else (if i < 16 then (if i < 13 then (if i < 12 then 312 else 368) else (if i < 14 then 384 else (if i < 15 then 381 else 952))) else (if i < 19 then (if i < 17 then 256 else (if i < 18 then 192 else 1480)) else (if i < 20 then 668 else (if i < 21 then 320 else 916))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 868 else 1296) else (if i < 25 then 430 else (if i < 26 then 1632 else 1472))) else (if i < 30 then (if i < 28 then 618 else (if i < 29 then 802 else 466)) else (if i < 31 then 712 else (if i < 32 then 955 else 247)))) else (if i < 39 then (if i < 36 then (if i < 34 then 1553 else (if i < 35 then 1486 else 848)) else (if i < 37 then 1313 else (if i < 38 then 832 else 1202))) else (if i < 42 then (if i < 40 then 373 else (if i < 41 then 1652 else 1308)) else (if i < 43 then 497 else (if i < 44 then 617 else 494))))))
  | 7 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 128) else (if i < 3 then 256 else (if i < 4 then 384 else 512))) else (if i < 8 then (if i < 6 then 255 else (if i < 7 then 510 else 765)) else (if i < 9 then 382 else (if i < 10 then 764 else 508)))) else (if i < 16 then (if i < 13 then (if i < 12 then 632 else 752) else (if i < 14 then 768 else (if i < 15 then 765 else 1968))) else (if i < 19 then (if i < 17 then 512 else (if i < 18 then 384 else 3104)) else (if i < 20 then 1368 else (if i < 21 then 640 else 1872))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 1808 else 2682) else (if i < 25 then 876 else (if i < 26 then 3504 else 3048))) else (if i < 30 then (if i < 28 then 1256 else (if i < 29 then 1632 else 968)) else (if i < 31 then 1469 else (if i < 32 then 1967 else 502)))) else (if i < 39 then (if i < 36 then (if i < 34 then 3277 else (if i < 35 then 3302 else 1816)) else (if i < 37 then 2783 else (if i < 38 then 1716 else 2469))) else (if i < 42 then (if i < 40 then 756 else (if i < 41 then 3496 else 2700)) else (if i < 43 then 1008 else (if i < 44 then 1256 else 1004))))))
  | 8 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 256) else (if i < 3 then 512 else (if i < 4 then 768 else 1024))) else (if i < 8 then (if i < 6 then 511 else (if i < 7 then 1022 else 1533)) else (if i < 9 then 766 else (if i < 10 then 1532 else 1020)))) else (if i < 16 then (if i < 13 then (if i < 12 then 1272 else 1520) else (if i < 14 then 1536 else (if i < 15 then 1533 else 4008))) else (if i < 19 then (if i < 17 then 1024 else (if i < 18 then 768 else 6388)) else (if i < 20 then 2772 else (if i < 21 then 1280 else 3788))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 3706 else 5474) else (if i < 25 then 1770 else (if i < 26 then 7338 else 6222))) else (if i < 30 then (if i < 28 then 2534 else (if i < 29 then 3294 else 1981)) else (if i < 31 then 2993 else (if i < 32 then 4002 else 1013)))) else (if i < 39 then (if i < 36 then (if i < 34 then 6781 else (if i < 35 then 7099 else 3797)) else (if i < 37 then 5777 else (if i < 38 then 3495 else 5015))) else (if i < 42 then (if i < 40 then 1523 else (if i < 41 then 7247 else 5499)) else (if i < 43 then 2031 else (if i < 44 then 2535 else 2026))))))
  | 9 => (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 512) else (if i < 3 then 1024 else (if i < 4 then 1536 else 2048))) else (if i < 8 then (if i < 6 then 1023 else (if i < 7 then 2046 else 3069)) else (if i < 9 then 1534 else (if i < 10 then 3068 else 2044)))) else (if i < 16 then (if i < 13 then (if i < 12 then 2552 else 3056) else (if i < 14 then 3072 else (if i < 15 then 3069 else 8096))) else (if i < 19 then (if i < 17 then 2048 else (if i < 18 then 1536 else 12996)) else (if i < 20 then 5584 else (if i < 21 then 2560 else 7624))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 7522 else 11080) else (if i < 25 then 3560 else (if i < 26 then 15116 else 12594))) else (if i < 30 then (if i < 28 then 5092 else (if i < 29 then 6620 else 4017)) else (if i < 31 then 6052 else (if i < 32 then 8084 else 2036)))) else (if i < 39 then (if i < 36 then (if i < 34 then 13856 else (if i < 35 then 14913 else 7814)) else (if i < 37 then 11830 else (if i < 38 then 7065 else 10120))) else (if i < 42 then (if i < 40 then 3058 else (if i < 41 then 14824 else 11113)) else (if i < 43 then 4078 else (if i < 44 then 5094 else 4072))))))
  | _ => 0

set_option maxRecDepth 3000 in
def qBaseCheck : (List.finRange 45).all (fun i =>
    qVector 0 i.val == if i.val = 0 then 0 else 1) = true := by decide +kernel

set_option maxRecDepth 3000 in
def qStepCheck : (List.finRange 9).all (fun n =>
    (List.finRange 45).all (fun i =>
      qVector (n.val + 1) i.val == ((qChildren i.val).map (qVector n.val)).sum)) = true := by
  decide +kernel

theorem qVector_base (i : ℕ) (hi : i < 45) :
    qVector 0 i = if i = 0 then 0 else 1 := by
  exact beq_iff_eq.mp (List.all_eq_true.mp qBaseCheck ⟨i,hi⟩ (List.mem_finRange _))

theorem qVector_step (n : ℕ) (hn : n < 9) (i : ℕ) (hi : i < 45) :
    qVector (n + 1) i = ((qChildren i).map (qVector n)).sum := by
  have h := List.all_eq_true.mp qStepCheck ⟨n,hn⟩ (List.mem_finRange _)
  exact beq_iff_eq.mp (List.all_eq_true.mp h ⟨i,hi⟩ (List.mem_finRange _))

theorem qCount_eq (n : ℕ) (hn : n < 10) (i : ℕ) (hi : i < 45) :
    qCount n i = qVector n i := by
  induction n generalizing i with
  | zero => exact (qVector_base i hi).symm
  | succ n ih =>
    change ((qChildren i).map (qCount n)).sum = qVector (n + 1) i
    rw [qVector_step n (by omega) i hi]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact ih (by omega) j (qChildren_lt i hi j hj)

def cf : ℕ → ℤ := fun j => [(2 : ℤ), -11, 25, -30, 20, -7, 1].getD j 0

set_option maxRecDepth 3000 in
def qRecCheck : (List.finRange 45).all (fun i =>
    decide (∑ j ∈ range 7, cf j * (qVector (3+j) i.val : ℤ) = 0)) = true := by
  decide +kernel

theorem qRec (i : ℕ) (hi : i < 45) :
    ∑ j ∈ range 7, cf j * (qVector (3+j) i : ℤ) = 0 := by
  exact of_decide_eq_true (List.all_eq_true.mp qRecCheck ⟨i,hi⟩ (List.mem_finRange _))

def qSum (n : ℕ) : ℕ := ∑ c : Col, if c 0 = 0 then qVector n (classOf none c) else 0

set_option maxRecDepth 3000 in
def qSum_values : qSum 0 = 32 ∧ qSum 1 = 233 ∧ qSum 2 = 851 ∧ qSum 3 = 2331 ∧
    qSum 4 = 5572 ∧ qSum 5 = 12404 ∧ qSum 6 = 26508 ∧ qSum 7 = 55260 ∧
    qSum 8 = 113427 := by decide +kernel

end OMA.S_oeis_a208641

-- Component: A208641Certificate

namespace OMA.S_oeis_a208641
open Finset

/-- The class table preserves every weighted transition sum whose dead-state weight is zero. -/
theorem class_sum (f : ℕ → ℕ) (hf : f 0 = 0) (p : Option Col) (c : Col) :
    (∑ d : Col, if TT p c (some d) = true then f (classOf (some c) d) else 0) =
      ((qChildren (classOf p c)).map f).sum := by
  apply A208641Lumping.sum_by_classes colRep colRep_bijective
    (fun d => TT p c (some d)) (classOf (some c)) (qChildren (classOf p c))
    _ f hf
  exact actualLive_sorted p c

/-- Discarding the zero class and merging equivalent states preserves counts at every length. -/
theorem w_eq_qCount (n : ℕ) (p : Option Col) (c : Col) :
    W TT n p c = qCount n (classOf p c) :=
  A208641Lumping.count_lumped TT classOf (fun i => if i = 0 then 0 else 1)
    qChildren rfl qChildren_zero base_class class_sum n p c

theorem w_eq_qVector (n : ℕ) (hn : n < 10) (p : Option Col) (c : Col) :
    W TT n p c = qVector n (classOf p c) :=
  (w_eq_qCount n p c).trans (qCount_eq n hn _ (classOf_lt p c))

theorem h0 : ∀ p c, ∑ j ∈ range 7, cf j * (W TT (3+j) p c : ℤ) = 0 := by
  intro p c
  calc
    _ = ∑ j ∈ range 7, cf j * (qVector (3+j) (classOf p c) : ℤ) := by
      apply sum_congr rfl
      intro j hj
      rw [w_eq_qVector (3+j) (by have := mem_range.mp hj; omega)]
    _ = 0 := qRec _ (classOf_lt p c)

theorem S_eq_qSum (n : ℕ) (hn : n < 10) : S n = qSum n := by
  simp only [S, qSum, w_eq_qVector n hn]

theorem S_values : S 0 = 32 ∧ S 1 = 233 ∧ S 2 = 851 ∧ S 3 = 2331 ∧
    S 4 = 5572 ∧ S 5 = 12404 ∧ S 6 = 26508 ∧ S 7 = 55260 ∧ S 8 = 113427 := by
  rw [S_eq_qSum 0 (by decide), S_eq_qSum 1 (by decide), S_eq_qSum 2 (by decide),
    S_eq_qSum 3 (by decide), S_eq_qSum 4 (by decide), S_eq_qSum 5 (by decide),
    S_eq_qSum 6 (by decide), S_eq_qSum 7 (by decide), S_eq_qSum 8 (by decide)]
  exact qSum_values

end OMA.S_oeis_a208641

-- Component: A208641Recurrence

namespace OMA.S_oeis_a208641

theorem hrecA (n : ℕ) : (a (n + 10) : ℚ) =
    7 * a (n + 9) - 20 * a (n + 8) + 30 * a (n + 7) - 25 * a (n + 6) +
      11 * a (n + 5) - 2 * a (n + 4) :=
  A208641RecurrenceCore.recurrence a S a_eq n (rec_S n cf h0)

theorem v1 : a 1 = 32 := by rw [a_eq 0]; exact S_values.1
theorem v2 : a 2 = 233 := by rw [a_eq 1]; exact S_values.2.1
theorem v3 : a 3 = 851 := by rw [a_eq 2]; exact S_values.2.2.1
theorem v4 : a 4 = 2331 := by rw [a_eq 3]; exact S_values.2.2.2.1
theorem v5 : a 5 = 5572 := by rw [a_eq 4]; exact S_values.2.2.2.2.1
theorem v6 : a 6 = 12404 := by rw [a_eq 5]; exact S_values.2.2.2.2.2.1
theorem v7 : a 7 = 26508 := by rw [a_eq 6]; exact S_values.2.2.2.2.2.2.1
theorem v8 : a 8 = 55260 := by rw [a_eq 7]; exact S_values.2.2.2.2.2.2.2.1
theorem v9 : a 9 = 113427 := by rw [a_eq 8]; exact S_values.2.2.2.2.2.2.2.2

end OMA.S_oeis_a208641

-- Component: A208641Algebra

namespace A208641Algebra
open PowerSeries

def closed (n : ℕ) : ℚ :=
  (792 * (7 * 2 ^ n - 10) - 3382 * (n : ℚ) - 539 * (n : ℚ) ^ 2 -
    38 * (n : ℚ) ^ 3 - (n : ℚ) ^ 4) / 24

def value (n : ℕ) : ℚ :=
  if n = 0 then 0 else if n = 1 then 32 else if n = 2 then 233 else
    if n = 3 then 851 else closed n

lemma value_closed (n : ℕ) (hn : 4 ≤ n) : value n = closed n := by
  simp only [value, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
    if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega)]

lemma recurrence (n : ℕ) (hn : 10 ≤ n) :
    value n - 7 * value (n - 1) + 20 * value (n - 2) - 30 * value (n - 3) + 25 * value (n - 4) - 11 * value (n - 5) + 2 * value (n - 6) = 0 := by
  rw [value_closed n (by omega), value_closed (n - 1) (by omega), value_closed (n - 2) (by omega), value_closed (n - 3) (by omega), value_closed (n - 4) (by omega), value_closed (n - 5) (by omega), value_closed (n - 6) (by omega)]
  unfold closed
  have hc (k : ℕ) (hk : k ≤ n) : ((n - k : ℕ) : ℚ) = (n : ℚ) - k := Nat.cast_sub hk
  have hp (k : ℕ) (hk : k ≤ 6) :
      (2 : ℚ) ^ (n - k) = 2 ^ (n - 6) * 2 ^ (6 - k) := by
    rw [← pow_add]; congr 1; omega
  have h0 := hp 0 (by decide)
  simp only [Nat.sub_zero] at h0
  rw [hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega), hc 5 (by omega), hc 6 (by omega),
    h0, hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide)]
  norm_num only [Nat.cast_ofNat]
  ring

lemma coeff_mk_mul_monomial (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then f (n - k) * c else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  split_ifs with h
  · rw [coeff_mul_C, coeff_mk]
  · rfl

set_option maxHeartbeats 1000000 in
lemma generating_function_product :
    PowerSeries.mk value * ((1 - X) ^ 5 * (1 - 2 * X) : PowerSeries ℚ) =
      X * (32 + 9 * X - 140 * X ^ 2 + 74 * X ^ 3 + 85 * X ^ 4 -
        37 * X ^ 5 - 34 * X ^ 6 + 4 * X ^ 7 + 8 * X ^ 8) := by
  have hd : ((1 - X) ^ 5 * (1 - 2 * X) : PowerSeries ℚ) =
      C (1) * X ^ 0 + C (-7) * X ^ 1 + C (20) * X ^ 2 + C (-30) * X ^ 3 + C (25) * X ^ 4 + C (-11) * X ^ 5 + C (2) * X ^ 6 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  have hn : (X * (32 + 9 * X - 140 * X ^ 2 + 74 * X ^ 3 + 85 * X ^ 4 -
      37 * X ^ 5 - 34 * X ^ 6 + 4 * X ^ 7 + 8 * X ^ 8) : PowerSeries ℚ) =
      C (32) * X ^ 1 + C (9) * X ^ 2 + C (-140) * X ^ 3 + C (74) * X ^ 4 + C (85) * X ^ 5 + C (-37) * X ^ 6 + C (-34) * X ^ 7 + C (4) * X ^ 8 + C (8) * X ^ 9 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  rw [hd, hn]
  ext n
  simp only [mul_add, map_add, coeff_mk_mul_monomial, coeff_C_mul_X_pow]
  by_cases h : 10 ≤ n
  · have hr := recurrence n h
    simp (disch := omega) only [if_pos, if_neg, Nat.sub_zero]
    linarith
  · interval_cases n <;> norm_num [value, closed]

lemma generating_function :
    PowerSeries.mk value =
      X * (32 + 9 * X - 140 * X ^ 2 + 74 * X ^ 3 + 85 * X ^ 4 -
        37 * X ^ 5 - 34 * X ^ 6 + 4 * X ^ 7 + 8 * X ^ 8) *
      ((1 - X) ^ 5 * (1 - 2 * X))⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq (by simp :
    constantCoeff ((1 - X) ^ 5 * (1 - 2 * X) : PowerSeries ℚ) ≠ 0)).2
  exact generating_function_product

theorem value_unique (f : ℕ → ℚ)
    (hi : ∀ n : ℕ, n < 10 → f n = value n)
    (hr : ∀ n : ℕ, 10 ≤ n →
      f n - 7 * f (n - 1) + 20 * f (n - 2) - 30 * f (n - 3) + 25 * f (n - 4) - 11 * f (n - 5) + 2 * f (n - 6) = 0) :
    ∀ n : ℕ, f n = value n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 10
    · exact hi n hn
    · have hf := hr n (by omega)
      have hv := recurrence n (by omega)
      rw [ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)] at hf
      linarith

end A208641Algebra

-- Component: A208641Final

namespace A208641Final
open OMA.S_oeis_a208641 A208641Algebra PowerSeries

theorem solution_of_counts
    (h1 : a 1 = 32) (h2 : a 2 = 233) (h3 : a 3 = 851) (h4 : a 4 = 2331) (h5 : a 5 = 5572) (h6 : a 6 = 12404) (h7 : a 7 = 26508) (h8 : a 8 = 55260) (h9 : a 9 = 113427)
    (hr : ∀ n : ℕ, (a (n + 10) : ℚ) =
      7 * a (n + 9) - 20 * a (n + 8) + 30 * a (n + 7) -
        25 * a (n + 6) + 11 * a (n + 5) - 2 * a (n + 4)) :
    type_of% @OMA.S_oeis_a208641.main := by
  let f : ℕ → ℚ := fun n => if n = 0 then 0 else (a n : ℚ)
  have hf : ∀ n : ℕ, f n = value n := by
    apply value_unique f
    · intro n hn
      interval_cases n <;> norm_num [f, value, closed, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    · intro n hn
      have h := hr (n - 10)
      rw [show n - 10 + 10 = n by omega, show n - 10 + 9 = n - 1 by omega,
        show n - 10 + 8 = n - 2 by omega, show n - 10 + 7 = n - 3 by omega,
        show n - 10 + 6 = n - 4 by omega, show n - 10 + 5 = n - 5 by omega,
        show n - 10 + 4 = n - 6 by omega] at h
      simp (disch := omega) only [f, if_neg]
      linarith
  constructor
  · change PowerSeries.mk f = _
    have he : f = value := funext hf
    rw [he]
    exact generating_function
  · intro n hn
    have h := hf n
    rw [value_closed n hn] at h
    simpa [f, show n ≠ 0 by omega, closed] using h

end A208641Final

-- Component: A208641Finish

theorem OMA.solution : type_of% @OMA.S_oeis_a208641.main :=
  A208641Final.solution_of_counts
    OMA.S_oeis_a208641.v1 OMA.S_oeis_a208641.v2 OMA.S_oeis_a208641.v3
    OMA.S_oeis_a208641.v4 OMA.S_oeis_a208641.v5 OMA.S_oeis_a208641.v6
    OMA.S_oeis_a208641.v7 OMA.S_oeis_a208641.v8 OMA.S_oeis_a208641.v9
    OMA.S_oeis_a208641.hrecA
