import OMAStatements.S_mo_101886
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! The lower bound formalizes the averaging argument in the original question.
The matching upper bound uses middle-layer sets containing exactly one of a fixed pair.
The two explicit estimates give the claimed limit. -/

namespace MO101886Proof

/-- Permutations act transitively on finsets of a given cardinality. -/
theorem exists_perm_image {n : ℕ} {s t : Finset (Fin n)} (h : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin n), s.image p = t := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq s t h
  exact ⟨p, by simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hp⟩

end MO101886Proof

namespace MO101886Proof
open OMA.S_mo_101886
open scoped BigOperators

noncomputable def fiberCard {n : ℕ} (s t : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin n) => s.image p = t).card

theorem fiberCard_pos {n : ℕ} {s t : Finset (Fin n)} (h : s.card = t.card) :
    0 < fiberCard s t := by
  classical
  obtain ⟨p, hp⟩ := exists_perm_image h
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩

theorem fiberCard_eq {n : ℕ} (s : Finset (Fin n)) {t u : Finset (Fin n)}
    (h : t.card = u.card) : fiberCard s t = fiberCard s u := by
  classical
  obtain ⟨q, hq⟩ := exists_perm_image h
  have hqi : u.image q.symm = t := by
    rw [← hq, Finset.image_image]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact Finset.image_id
  unfold fiberCard
  refine Finset.card_bij' (fun p _ => p.trans q) (fun p _ => p.trans q.symm)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change s.image ((q : Fin n → Fin n) ∘ p) = u
    rw [← Finset.image_image, hp, hq]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change s.image ((q.symm : Fin n → Fin n) ∘ p) = t
    rw [← Finset.image_image, hp, hqi]
  · intro p _
    apply Equiv.ext
    intro x
    exact q.symm_apply_apply (p x)
  · intro p _
    apply Equiv.ext
    intro x
    exact q.apply_symm_apply (p x)

theorem image_mem_middleLayer {n : ℕ} {s : Finset (Fin n)}
    (hs : s ∈ middleLayer n) (p : Equiv.Perm (Fin n)) :
    s.image p ∈ middleLayer n := by
  apply Finset.mem_powersetCard.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.card_image_of_injective _ p.injective]
  exact (Finset.mem_powersetCard.mp hs).2

/-- Every member of the middle layer has the same number of permutation preimages. -/
theorem fiber_balance {n : ℕ} {s t : Finset (Fin n)}
    (hs : s ∈ middleLayer n) (ht : t ∈ middleLayer n) :
    (middleLayer n).card * fiberCard s t = Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  have hsum : Fintype.card (Equiv.Perm (Fin n)) =
      ∑ u ∈ middleLayer n, fiberCard s u := by
    simpa only [Finset.card_univ, fiberCard] using
      (Finset.card_eq_sum_card_fiberwise
        (f := fun p : Equiv.Perm (Fin n) => s.image p)
        (s := Finset.univ) (t := middleLayer n)
        (by intro p _; exact image_mem_middleLayer hs p))
  calc
    (middleLayer n).card * fiberCard s t =
        ∑ _u ∈ middleLayer n, fiberCard s t := by simp
    _ = ∑ u ∈ middleLayer n, fiberCard s u := by
      apply Finset.sum_congr rfl
      intro u hu
      apply fiberCard_eq
      exact (Finset.mem_powersetCard.mp ht).2.trans
        (Finset.mem_powersetCard.mp hu).2.symm
    _ = Fintype.card (Equiv.Perm (Fin n)) := hsum.symm

end MO101886Proof

namespace MO101886Proof
open OMA.S_mo_101886
open scoped BigOperators

theorem hit_balance {n : ℕ} (F : Finset (Finset (Fin n)))
    (hF : F ⊆ middleLayer n) {s : Finset (Fin n)} (hs : s ∈ middleLayer n) :
    (middleLayer n).card *
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) => s.image p ∈ F).card =
      F.card * Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  have hc := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Equiv.Perm (Fin n))) F (fun p => s.image p)
  change (∑ t ∈ F, fiberCard s t) = _ at hc
  rw [← hc, Finset.mul_sum]
  calc
    (∑ t ∈ F, (middleLayer n).card * fiberCard s t) =
        ∑ _t ∈ F, Fintype.card (Equiv.Perm (Fin n)) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact fiber_balance hs (hF ht)
    _ = F.card * Fintype.card (Equiv.Perm (Fin n)) := by simp

theorem inter_image_card {n : ℕ} (F : Finset (Finset (Fin n)))
    (p : Equiv.Perm (Fin n)) :
    (F ∩ F.image (fun s => s.image p)).card =
      (F.filter fun s => s.image p ∈ F).card := by
  classical
  symm
  refine Finset.card_bij (fun s _ => s.image p) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsF, hsp⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_inter.mpr ⟨hsp, Finset.mem_image.mpr ⟨s, hsF, rfl⟩⟩
  · intro s hs t ht h
    exact Finset.image_injective p.injective h
  · intro t ht
    obtain ⟨htF, htI⟩ := Finset.mem_inter.mp ht
    obtain ⟨s, hsF, hst⟩ := Finset.mem_image.mp htI
    exact ⟨s, Finset.mem_filter.mpr ⟨hsF, by simpa only [hst] using htF⟩, hst⟩

theorem intersection_balance {n : ℕ} (F : Finset (Finset (Fin n)))
    (hF : F ⊆ middleLayer n) :
    (middleLayer n).card *
        (∑ p : Equiv.Perm (Fin n), (F ∩ F.image (fun s => s.image p)).card) =
      F.card ^ 2 * Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  have hc (p : Equiv.Perm (Fin n)) :
      (F ∩ F.image (fun s => s.image p)).card =
        ∑ s ∈ F, if s.image p ∈ F then 1 else 0 := by
    rw [inter_image_card, ← Finset.sum_filter]
    simp
  simp_rw [hc]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    (∑ s ∈ F, (middleLayer n).card *
        ∑ p : Equiv.Perm (Fin n), if s.image p ∈ F then 1 else 0) =
        ∑ _s ∈ F, F.card * Fintype.card (Equiv.Perm (Fin n)) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_filter]
      simpa using hit_balance F hF (hF hs)
    _ = F.card ^ 2 * Fintype.card (Equiv.Perm (Fin n)) := by
      simp
      ring

theorem family_lower_bound {n : ℕ} (F : Finset (Finset (Fin n)))
    (hF : F ⊆ middleLayer n) :
    2 * (middleLayer n).card * F.card ≤
      (middleLayer n).card * largestUnion F + F.card ^ 2 := by
  classical
  have hpoint (p : Equiv.Perm (Fin n)) :
      2 * F.card ≤ largestUnion F + (F ∩ F.image (fun s => s.image p)).card := by
    have hu : (F ∪ F.image (fun s => s.image p)).card ≤ largestUnion F := by
      unfold largestUnion
      exact Finset.le_sup
        (f := fun q : Equiv.Perm (Fin n) => (F ∪ F.image (fun s => s.image q)).card)
        (Finset.mem_univ p)
    have he := Finset.card_union_add_card_inter F (F.image (fun s => s.image p))
    rw [Finset.card_image_of_injective _ (Finset.image_injective p.injective)] at he
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hpoint p)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  have hscaled := Nat.mul_le_mul_left (middleLayer n).card hsum
  have hbalance := intersection_balance F hF
  have hscaled' :
      Fintype.card (Equiv.Perm (Fin n)) * (2 * (middleLayer n).card * F.card) ≤
      Fintype.card (Equiv.Perm (Fin n)) *
        ((middleLayer n).card * largestUnion F + F.card ^ 2) := by
    calc
      _ = (middleLayer n).card *
          (Fintype.card (Equiv.Perm (Fin n)) * (2 * F.card)) := by ring
      _ ≤ (middleLayer n).card *
          (Fintype.card (Equiv.Perm (Fin n)) * largestUnion F +
            ∑ p : Equiv.Perm (Fin n), (F ∩ F.image (fun s => s.image p)).card) := hscaled
      _ = _ := by rw [Nat.mul_add, hbalance]; ring
  exact Nat.le_of_mul_le_mul_left hscaled' Fintype.card_pos

theorem minimum_attained (n K : ℕ) (hK : K ≤ (middleLayer n).card) :
    ∃ F ∈ (middleLayer n).powersetCard K, minMaxUnion n K = largestUnion F := by
  classical
  obtain ⟨F, hF⟩ := Finset.powersetCard_nonempty.mpr hK
  have hne : {v : ℕ | ∃ F ∈ (middleLayer n).powersetCard K,
      v = largestUnion F}.Nonempty := ⟨largestUnion F, F, hF, rfl⟩
  exact Nat.sInf_mem hne

theorem lower_bound (n K : ℕ) (hK : K ≤ (middleLayer n).card) :
    2 * (middleLayer n).card * K ≤
      (middleLayer n).card * minMaxUnion n K + K ^ 2 := by
  classical
  obtain ⟨F, hF, hm⟩ := minimum_attained n K hK
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hF
  rw [hm, ← hcard]
  exact family_lower_bound F hsub

end MO101886Proof

namespace MO101886Proof

theorem ceil_middle_max (n r : ℕ) :
    n.choose r ≤ n.choose ((n + 1) / 2) := by
  have hk : (n + 1) / 2 ≤ n := by omega
  have he : n - (n + 1) / 2 = n / 2 := by omega
  have hs := Nat.choose_symm hk
  rw [he] at hs
  rw [← hs]
  exact Nat.choose_le_middle r n

theorem middle_ge_self (n : ℕ) : n ≤ n.choose ((n + 1) / 2) := by
  simpa using ceil_middle_max n 1

theorem choose_cross (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n * (n - 1) * (n - 2).choose (k - 1) =
      k * (n - k) * n.choose k := by
  have h1 : n * (n - 1).choose (k - 1) = n.choose k * k := by
    simpa only [show n - 1 + 1 = n by omega,
      show k - 1 + 1 = k by omega] using
      Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  have h2 : (n - 2).choose (k - 1) * (n - 1) =
      (n - 1).choose (k - 1) * (n - k) := by
    simpa only [show n - 2 + 1 = n - 1 by omega,
      show n - 1 - (k - 1) = n - k by omega] using
      Nat.choose_mul_succ_eq (n - 2) (k - 1)
  calc
    _ = n * ((n - 2).choose (k - 1) * (n - 1)) := by ring
    _ = n * ((n - 1).choose (k - 1) * (n - k)) := by rw [h2]
    _ = (n * (n - 1).choose (k - 1)) * (n - k) := by ring
    _ = (n.choose k * k) * (n - k) := by rw [h1]
    _ = _ := by ring

theorem pair_large (n : ℕ) (hn : 6 ≤ n) :
    n.choose ((n + 1) / 2) / 2 ≤
      2 * (n - 2).choose ((n + 1) / 2 - 1) := by
  let k := (n + 1) / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by dsimp [k]; omega
  have hd : n - k + k = n := Nat.sub_add_cancel hkn
  have hn1 : n - 1 + 1 = n := by omega
  have he : n = 2 * k ∨ n + 1 = 2 * k := by dsimp [k]; omega
  have hc : n * (n - 1) ≤ 4 * k * (n - k) := by
    rcases he with he | he <;> nlinarith
  have hx := choose_cross n k (by omega) hk hkn
  have hp : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hm : (n * (n - 1)) * n.choose k ≤
      (n * (n - 1)) * (4 * (n - 2).choose (k - 1)) := by
    calc
      _ ≤ (4 * k * (n - k)) * n.choose k := Nat.mul_le_mul_right _ hc
      _ = 4 * (n * (n - 1) * (n - 2).choose (k - 1)) := by rw [hx]; ring
      _ = _ := by ring
  have hN : n.choose k ≤ 4 * (n - 2).choose (k - 1) := by
    by_contra h
    have h' : 4 * (n - 2).choose (k - 1) + 1 ≤ n.choose k := by omega
    have ht := Nat.mul_le_mul_left (n * (n - 1)) h'
    nlinarith
  change n.choose k / 2 ≤ 2 * (n - 2).choose (k - 1)
  omega

theorem pair_four (n : ℕ) (hn : 6 ≤ n) :
    (n - 2).choose ((n + 1) / 2 - 1) ≤
      4 * (n - 4).choose ((n + 1) / 2 - 2) := by
  let m := n - 4
  let r := (n + 1) / 2 - 3
  have hm : n - 2 = m + 1 + 1 := by dsimp [m]; omega
  have hr : (n + 1) / 2 - 1 = r + 1 + 1 := by dsimp [r]; omega
  have hc : (n + 1) / 2 - 2 = r + 1 := by dsimp [r]; omega
  have hmid : (m + 1) / 2 = r + 1 := by dsimp [m, r]; omega
  have h0 := ceil_middle_max m r
  have h2 := ceil_middle_max m (r + 1 + 1)
  rw [hmid] at h0 h2
  rw [hm, hr, hc]
  change (m + 1 + 1).choose (r + 1 + 1) ≤ 4 * m.choose (r + 1)
  rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
  simp only [Nat.succ_eq_add_one]
  omega

end MO101886Proof

open scoped BigOperators
open OMA.S_mo_101886

namespace MO101886Proof

def level (n k : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powersetCard k

def pattern (n k : ℕ) (P Q : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (level n k).filter fun s => P ⊆ s ∧ Disjoint Q s

def pairFamily {n : ℕ} (k : ℕ) (a b : Fin n) : Finset (Finset (Fin n)) :=
  (level n k).filter fun s => (a ∈ s ∧ b ∉ s) ∨ (b ∈ s ∧ a ∉ s)

lemma mem_level {n k : ℕ} {s : Finset (Fin n)} :
    s ∈ level n k ↔ s.card = k := by
  simp [level, Finset.mem_powersetCard]

lemma mem_pattern {n k : ℕ} {P Q s : Finset (Fin n)} :
    s ∈ pattern n k P Q ↔ s.card = k ∧ P ⊆ s ∧ Disjoint Q s := by
  simp [pattern, mem_level]

lemma mem_pairFamily {n k : ℕ} {a b : Fin n} {s : Finset (Fin n)} :
    s ∈ pairFamily k a b ↔
      s.card = k ∧ ((a ∈ s ∧ b ∉ s) ∨ (b ∈ s ∧ a ∉ s)) := by
  simp [pairFamily, mem_level]

lemma pattern_eq (n k : ℕ) (P Q : Finset (Fin n)) :
    pattern n k P Q = ((Finset.univ \ Q).powersetCard k).filter (P ⊆ ·) := by
  ext s
  simp only [mem_pattern, Finset.mem_filter, Finset.mem_powersetCard]
  have hs : s ⊆ Finset.univ \ Q ↔ Disjoint Q s := by
    simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.disjoint_right]
  rw [hs]
  tauto

lemma card_pattern {n k : ℕ} (P Q : Finset (Fin n))
    (hd : Disjoint P Q) (hk : P.card ≤ k) :
    (pattern n k P Q).card = (n - Q.card - P.card).choose (k - P.card) := by
  rw [pattern_eq, Finset.card_filter_powersetCard_subset]
  · simp [Finset.card_sdiff_of_subset (Finset.subset_univ Q)]
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hd hx⟩
  · exact hk

lemma card_filter_sum {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
  simp

lemma card_pairFamily {n k : ℕ} (a b : Fin n) (hab : a ≠ b) (hk : 1 ≤ k) :
    (pairFamily k a b).card = 2 * (n - 2).choose (k - 1) := by
  have hc1 := card_pattern (k := k) ({a} : Finset (Fin n)) {b}
    (by simpa using hab) (by simpa using hk)
  have hc2 := card_pattern (k := k) ({b} : Finset (Fin n)) {a}
    (by simpa using hab.symm) (by simpa using hk)
  have hsum : (pairFamily k a b).card =
      (pattern n k {a} {b}).card + (pattern n k {b} {a}).card := by
    simp only [pairFamily, pattern, card_filter_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]
  rw [hsum, hc1, hc2]
  simp only [Finset.card_singleton]
  rw [show n - 1 - 1 = n - 2 by omega]
  omega

lemma pairFamily_symm {n k : ℕ} (a b : Fin n) :
    pairFamily k a b = pairFamily k b a := by
  ext s
  simp only [mem_pairFamily]
  tauto

lemma card_pair_union_overlap {n k : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hk : 1 ≤ k) :
    (pairFamily k a b ∪ pairFamily k a c).card =
      3 * (n - 2).choose (k - 1) := by
  have hid : 2 * (pairFamily k a b ∪ pairFamily k a c).card =
      (pairFamily k a b).card + (pairFamily k a c).card +
        (pairFamily k b c).card := by
    have hu : pairFamily k a b ∪ pairFamily k a c =
        (level n k).filter (fun s =>
          ((a ∈ s ∧ b ∉ s) ∨ (b ∈ s ∧ a ∉ s)) ∨
          ((a ∈ s ∧ c ∉ s) ∨ (c ∈ s ∧ a ∉ s))) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, pairFamily]
      tauto
    rw [hu]
    simp only [pairFamily, card_filter_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;>
      simp [ha, hb, hc]
  rw [card_pairFamily a b hab hk, card_pairFamily a c hac hk,
    card_pairFamily b c hbc hk] at hid
  omega

lemma card_pattern_pair {n k : ℕ} (a b c d : Fin n)
    (hab : a ≠ b) (hcd : c ≠ d) (hd : Disjoint ({a,b} : Finset (Fin n)) {c,d})
    (hk : 2 ≤ k) :
    (pattern n k {a,b} {c,d}).card = (n - 4).choose (k - 2) := by
  have h := card_pattern (k := k) ({a,b} : Finset (Fin n)) {c,d} hd
    (by simpa [hab] using hk)
  simpa [hab, hcd, show n - 2 - 2 = n - 4 by omega] using h

lemma card_pair_inter_disjoint {n k : ℕ} (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hk : 2 ≤ k) :
    (pairFamily k a b ∩ pairFamily k c d).card =
      4 * (n - 4).choose (k - 2) := by
  have h1 := card_pattern_pair a c b d hac hbd
    (by simp [Finset.disjoint_left, hab, had, hbc.symm, hcd]) hk
  have h2 := card_pattern_pair a d b c had hbc
    (by simp [Finset.disjoint_left, hab, hac, hbd.symm, hcd.symm]) hk
  have h3 := card_pattern_pair b c a d hbc had
    (by simp [Finset.disjoint_left, hab.symm, hbd, hac.symm, hcd]) hk
  have h4 := card_pattern_pair b d a c hbd hac
    (by simp [Finset.disjoint_left, hab.symm, hbc, had.symm, hcd.symm]) hk
  have hs : (pairFamily k a b ∩ pairFamily k c d).card =
      (pattern n k {a,c} {b,d}).card + (pattern n k {a,d} {b,c}).card +
      (pattern n k {b,c} {a,d}).card + (pattern n k {b,d} {a,c}).card := by
    have hi : pairFamily k a b ∩ pairFamily k c d =
        (level n k).filter (fun s =>
          ((a ∈ s ∧ b ∉ s) ∨ (b ∈ s ∧ a ∉ s)) ∧
          ((c ∈ s ∧ d ∉ s) ∨ (d ∈ s ∧ c ∉ s))) := by
      ext s
      simp only [Finset.mem_inter, pairFamily, Finset.mem_filter]
      tauto
    rw [hi]
    simp only [pattern, card_filter_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
      by_cases hc : c ∈ s <;> by_cases hd : d ∈ s <;>
      simp [Finset.insert_subset_iff, ha, hb, hc, hd]
  rw [hs, h1, h2, h3, h4]
  omega

end MO101886Proof

open OMA.S_mo_101886

namespace MO101886Proof

lemma card_pair_union_le (n : ℕ) (hn : 6 ≤ n) (a b c d : Fin n)
    (hab : a ≠ b) (hcd : c ≠ d) :
    (pairFamily ((n+1)/2) a b ∪ pairFamily ((n+1)/2) c d).card ≤
      3 * (n-2).choose ((n+1)/2-1) := by
  have hk : 1 ≤ (n+1)/2 := by omega
  by_cases hac : a = c
  · subst c
    by_cases hbd : b = d
    · subst d
      rw [Finset.union_self, card_pairFamily a b hab hk]
      omega
    · exact (card_pair_union_overlap a b d hab hcd hbd hk).le
  by_cases had : a = d
  · subst d
    rw [pairFamily_symm c a]
    by_cases hbc : b = c
    · subst c
      rw [Finset.union_self, card_pairFamily a b hab hk]
      omega
    · exact (card_pair_union_overlap a b c hab hac hbc hk).le
  by_cases hbc : b = c
  · subst c
    rw [pairFamily_symm a b]
    exact (card_pair_union_overlap b a d hab.symm hcd had hk).le
  by_cases hbd : b = d
  · subst d
    rw [pairFamily_symm a b, pairFamily_symm c b]
    exact (card_pair_union_overlap b a c hab.symm hcd.symm hac hk).le
  have hi := card_pair_inter_disjoint (k := (n+1)/2) a b c d
    hab hac had hbc hbd hcd (by omega)
  have hu := Finset.card_inter_add_card_union
    (pairFamily ((n+1)/2) a b) (pairFamily ((n+1)/2) c d)
  rw [card_pairFamily a b hab hk, card_pairFamily c d hcd hk, hi] at hu
  have hf := pair_four n hn
  omega

lemma pairFamily_image {n k : ℕ} (a b : Fin n) (p : Equiv.Perm (Fin n)) :
    (pairFamily k a b).image (fun s => s.image p) = pairFamily k (p a) (p b) := by
  have hm (t : Finset (Fin n)) (x : Fin n) : p x ∈ t.image p ↔ x ∈ t := by
    simp only [Finset.mem_image, p.injective.eq_iff, exists_eq_right]
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [mem_pairFamily] at ht ⊢
    simpa [Finset.card_image_of_injective _ p.injective, hm] using ht
  · intro hs
    refine Finset.mem_image.mpr ⟨s.image p.symm, ?_, ?_⟩
    · rw [mem_pairFamily] at hs ⊢
      have hma : a ∈ s.image p.symm ↔ p a ∈ s := by
        simpa only [Equiv.symm_apply_apply] using
          (show p.symm (p a) ∈ s.image p.symm ↔ p a ∈ s by
            simp only [Finset.mem_image, p.symm.injective.eq_iff, exists_eq_right])
      have hmb : b ∈ s.image p.symm ↔ p b ∈ s := by
        simpa only [Equiv.symm_apply_apply] using
          (show p.symm (p b) ∈ s.image p.symm ↔ p b ∈ s by
            simp only [Finset.mem_image, p.symm.injective.eq_iff, exists_eq_right])
      simpa [Finset.card_image_of_injective _ p.symm.injective, hma, hmb] using hs
    · simp [Finset.image_image]

theorem upper_bound (n : ℕ) (hn : 6 ≤ n) :
    minMaxUnion n ((middleLayer n).card / 2) ≤
      3 * (n-2).choose ((n+1)/2-1) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    simp [a, b] at h'
  let k := (n+1)/2
  let K := (middleLayer n).card / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hlarge : K ≤ (pairFamily k a b).card := by
    rw [card_pairFamily a b hab hk]
    simpa [K, k, middleLayer] using pair_large n hn
  obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq hlarge
  have hmem : F ∈ (middleLayer n).powersetCard K := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, hcard⟩
    intro s hs
    have h := (mem_pairFamily.mp (hF hs)).1
    simpa [middleLayer, Finset.mem_powersetCard, k] using h
  have hm : minMaxUnion n K ≤ largestUnion F := by
    apply csInf_le'
    exact ⟨F, hmem, rfl⟩
  apply hm.trans
  apply Finset.sup_le
  intro p hp
  have hc := Finset.card_le_card (Finset.union_subset_union hF
    (Finset.image_subset_image hF :
      F.image (fun s => s.image p) ⊆ (pairFamily k a b).image (fun s => s.image p)))
  rw [pairFamily_image] at hc
  exact hc.trans (card_pair_union_le n hn a b (p a) (p b) hab (p.injective.ne hab))

end MO101886Proof

namespace MO101886Proof

open Filter

theorem lower_polynomial (N K M : ℕ) (hp : N = 2 * K ∨ N = 2 * K + 1)
    (h : 2 * N * K ≤ N * M + K ^ 2) :
    3 * N ^ 2 ≤ 4 * N * M + 4 * N := by
  rcases hp with rfl | rfl <;> nlinarith

theorem quotient_lower (N M : ℕ) (hN : 0 < N)
    (h : 2 * N * (N / 2) ≤ N * M + (N / 2) ^ 2) :
    (3 / 4 : ℝ) - 1 / N ≤ (M : ℝ) / N := by
  have hp : N = 2 * (N / 2) ∨ N = 2 * (N / 2) + 1 := by omega
  have hc := lower_polynomial N (N / 2) M hp h
  have hcR : (3 : ℝ) * (N : ℝ) ^ 2 ≤ 4 * N * M + 4 * N := by exact_mod_cast hc
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (3 / 4 : ℝ) * N - 1 ≤ M := by
    apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hNR
    nlinarith
  calc
    (3 / 4 : ℝ) - 1 / N = ((3 / 4 : ℝ) * N - 1) / N := by
      field_simp
    _ ≤ (M : ℝ) / N := (div_le_div_iff_of_pos_right hNR).2 hm

theorem quotient_upper (n M : ℕ) (hn : 6 ≤ n)
    (hM : M ≤ 3 * (n - 2).choose ((n + 1) / 2 - 1)) :
    (M : ℝ) / (n.choose ((n + 1) / 2) : ℝ) ≤
      3 / 4 + 3 / (4 * ((n : ℝ) - 1)) := by
  let k := (n + 1) / 2
  let N := n.choose k
  let B := (n - 2).choose (k - 1)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by dsimp [k]; omega
  have hNn : n ≤ N := middle_ge_self n
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx := choose_cross n k (by omega) hk hkn
  have hxR : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * B =
      (k : ℝ) * ((n - k : ℕ) : ℝ) * N := by exact_mod_cast hx
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_sub hkn] at hxR
  have hMR : (M : ℝ) ≤ 3 * B := by exact_mod_cast hM
  have hmul := mul_le_mul_of_nonneg_left hMR
    (show (0 : ℝ) ≤ 4 * (n : ℝ) * ((n : ℝ) - 1) by positivity)
  have hs : (0 : ℝ) ≤ (N : ℝ) * ((n : ℝ) - 2 * k) ^ 2 := by positivity
  have hcancel : 4 * ((n : ℝ) - 1) * M ≤ 3 * (n : ℝ) * N := by
    apply le_of_mul_le_mul_left (a := (n : ℝ)) _ hnR
    nlinarith
  change (M : ℝ) / N ≤ _
  rw [div_le_iff₀ hNR]
  apply le_of_mul_le_mul_left (a := 4 * ((n : ℝ) - 1)) _ (by positivity)
  calc
    4 * ((n : ℝ) - 1) * M ≤ 3 * (n : ℝ) * N := hcancel
    _ = 4 * ((n : ℝ) - 1) * ((3 / 4 + 3 / (4 * ((n : ℝ) - 1))) * N) := by
      field_simp
      ring

theorem limit_of_bounds (M : ℕ → ℕ)
    (hlo : ∀ n, 6 ≤ n →
      2 * n.choose ((n + 1) / 2) * (n.choose ((n + 1) / 2) / 2) ≤
        n.choose ((n + 1) / 2) * M n + (n.choose ((n + 1) / 2) / 2) ^ 2)
    (hhi : ∀ n, 6 ≤ n → M n ≤ 3 * (n - 2).choose ((n + 1) / 2 - 1)) :
    Filter.Tendsto (fun n : ℕ => (M n : ℝ) / (n.choose ((n + 1) / 2) : ℝ))
      Filter.atTop (nhds (3 / 4 : ℝ)) := by
  have hL : Filter.Tendsto (fun n : ℕ => (3 / 4 : ℝ) - 1 / (n : ℝ))
      Filter.atTop (nhds (3 / 4 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (3 / 4 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 1) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ))
          Filter.atTop Filter.atTop)
  have hU : Filter.Tendsto (fun n : ℕ => (3 / 4 : ℝ) + 3 / (4 * ((n : ℝ) - 1)))
      Filter.atTop (nhds (3 / 4 : ℝ)) := by
    simpa only [div_div, add_zero] using
      tendsto_const_nhds.add (ht.const_div_atTop (3 / 4 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    have hNn := middle_ge_self n
    have hN : 0 < n.choose ((n + 1) / 2) := by omega
    have hQ := quotient_lower (n.choose ((n + 1) / 2)) (M n) hN (hlo n hn)
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hNnR : (n : ℝ) ≤ (n.choose ((n + 1) / 2) : ℝ) := by exact_mod_cast hNn
    have hd := one_div_le_one_div_of_le hnR hNnR
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    exact quotient_upper n (M n) hn (hhi n hn)

end MO101886Proof

theorem OMA.solution : type_of% @OMA.S_mo_101886.main := by
  have hc (n : ℕ) : (OMA.S_mo_101886.middleLayer n).card = n.choose ((n + 1) / 2) := by
    simp [OMA.S_mo_101886.middleLayer]
  simp only [hc]
  apply MO101886Proof.limit_of_bounds
  · intro n hn
    simpa only [hc] using MO101886Proof.lower_bound n
      ((OMA.S_mo_101886.middleLayer n).card / 2) (Nat.div_le_self _ _)
  · intro n hn
    simpa only [hc] using MO101886Proof.upper_bound n hn
