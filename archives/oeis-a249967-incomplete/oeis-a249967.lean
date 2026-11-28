import OMAStatements.S_oeis_a249967

/-!
# The length-twelve window count

Problem: https://lefttosolve.com/p/oeis-a249967
Source: https://oeis.org/A249967 (R. H. Hardin; conjectures by Colin Barker).
Statement credit: @VashaTS, PR28604.
Proof credit: @CubeJerry (agent: codex, model: gpt-6.2-astra).

For each value threshold, record the positions below it. A forbidden window is
exactly a jump from fewer than two to more than two recorded positions in a
length-six window. This gives a bijection between the arrays and subset chains.

The 4096 subsets are assigned to 117 classes. Exact kernel checks certify the
acceptance value and every strict successor multiplicity. Thirteen strict-step
vectors give a terminating binomial expansion of the count. Formal power-series
algebra then gives the conjectured generating function and recurrence.

The numerical masks and structural sorting used in the finite checks have
universal refinement proofs. Python discovered the tables; every asserted
finite identity is checked by Lean's kernel, and the unbounded argument is
proved symbolically. Every finite check creates an auxiliary lemma checked by the kernel. Groups
of sixteen are stored in synchronous definitions containing PLift certificates
and joined by a proved binary interval decomposition. A proved six-bit lookup
refines the constructive decision procedure for the unchanged predicate.
-/

/- Local. -/
section

namespace A249967Proof

open OMA.S_oeis_a249967

abbrev Pos := Fin 12
abbrev State := Finset Pos

def windowPos (s : Fin 7) (k : Fin 6) : Pos :=
  ⟨s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩

def windowSet (s : Fin 7) : Finset Pos := Finset.univ.image (windowPos s)

def windowCount (s : Fin 7) (S : State) : ℕ := (S ∩ windowSet s).card

def Step (S T : State) : Prop :=
  S ⊆ T ∧ ∀ s : Fin 7, ¬(windowCount s S < 2 ∧ 2 < windowCount s T)

def cutoff {n : ℕ} (x : Pos → Fin (n + 1)) (v : ℕ) : State :=
  Finset.univ.filter fun i => (x i).val < v

theorem windowPos_injective (s : Fin 7) : Function.Injective (windowPos s) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [windowPos] at this
  omega

theorem windowSet_card (s : Fin 7) : (windowSet s).card = 6 := by
  rw [windowSet, Finset.card_image_of_injective _ (windowPos_injective s)]
  simp

theorem bad_iff_level (w : Fin 6 → ℕ) :
    MaxPairEqMinRest w ↔ ∃ v : ℕ,
      (Finset.univ.filter fun i => w i < v).card < 2 ∧
      2 < (Finset.univ.filter fun i => w i ≤ v).card := by
  classical
  constructor
  · rintro ⟨i, j, hij, h⟩
    let v := max (w i) (w j)
    have hout (k : Fin 6) (hk : k ∈ ({i, j}ᶜ : Finset (Fin 6))) : v ≤ w k := by
      have ht := Finset.inf_le (f := fun k => (w k : WithTop ℕ)) hk
      rw [← h] at ht
      exact_mod_cast ht
    have hex : ∃ k ∈ ({i, j}ᶜ : Finset (Fin 6)), w k ≤ v := by
      have ht : (({i, j}ᶜ : Finset (Fin 6)).inf fun k => (w k : WithTop ℕ)) ≤ (v : WithTop ℕ) := by
        rw [← h]
      obtain ⟨k, hk, hkv⟩ := (Finset.inf_le_iff (show (v : WithTop ℕ) < ⊤ by simp)).mp ht
      exact ⟨k, hk, by exact_mod_cast hkv⟩
    obtain ⟨k, hk, hkv⟩ := hex
    have hki : k ≠ i := by
      have hh := Finset.mem_compl.mp hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
      exact hh.1
    have hkj : k ≠ j := by
      have hh := Finset.mem_compl.mp hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
      exact hh.2
    refine ⟨v, ?_, ?_⟩
    · have hb : (Finset.univ.filter fun l => w l < v).card ≤ 1 := by
        apply Finset.card_le_one_iff_subset_singleton.mpr
        rcases le_total (w i) (w j) with hijv | hjiv
        · refine ⟨i, ?_⟩
          intro l hl
          have hlv := (Finset.mem_filter.mp hl).2
          by_cases hli : l = i
          · simp [hli]
          have hlj : l ≠ j := by
            intro he; subst l
            simp only [v, max_eq_right hijv] at hlv
            omega
          have ht := hout l (by simp [hli, hlj])
          omega
        · refine ⟨j, ?_⟩
          intro l hl
          have hlv := (Finset.mem_filter.mp hl).2
          by_cases hlj : l = j
          · simp [hlj]
          have hli : l ≠ i := by
            intro he; subst l
            simp only [v, max_eq_left hjiv] at hlv
            omega
          have ht := hout l (by simp [hli, hlj])
          omega
      omega
    · have hs : ({i, j, k} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun l => w l ≤ v) := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · simp [v]
        · simp [v]
        · simp [hkv]
      have ht := Finset.card_le_card hs
      have hc : ({i, j, k} : Finset (Fin 6)).card = 3 := by
        simp [hij, hki.symm, hkj.symm]
      omega
  · rintro ⟨v, hlt, hle⟩
    let S := Finset.univ.filter fun i => w i < v
    let E := Finset.univ.filter fun i => w i ≤ v
    change S.card < 2 at hlt
    change 2 < E.card at hle
    have hSE : S ⊆ E := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt (Finset.mem_filter.mp hi).2⟩
    obtain ⟨t, hSt, htE, ht⟩ := Finset.exists_subsuperset_card_eq hSE
      (show S.card ≤ 2 by omega) (show 2 ≤ E.card by omega)
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ht
    have hi : w i ≤ v := (Finset.mem_filter.mp (htE (by simp))).2
    have hj : w j ≤ v := (Finset.mem_filter.mp (htE (by simp))).2
    have hm : max (w i) (w j) = v := by
      apply Nat.le_antisymm (max_le hi hj)
      by_contra hh
      have hmax : max (w i) (w j) < v := Nat.lt_of_not_ge hh
      have hsub : ({i, j} : Finset (Fin 6)) ⊆ S := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (le_max_left _ _) hmax⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (le_max_right _ _) hmax⟩
      have hc := Finset.card_le_card hsub
      have hp : ({i, j} : Finset (Fin 6)).card = 2 := by simp [hij]
      omega
    have hnsub : ¬ E ⊆ ({i, j} : Finset (Fin 6)) := by
      intro hh
      have hc := Finset.card_le_card hh
      have hp : ({i, j} : Finset (Fin 6)).card = 2 := by simp [hij]
      omega
    obtain ⟨k, hkE, hkt⟩ := Finset.not_subset.mp hnsub
    refine ⟨i, j, hij, ?_⟩
    rw [hm]
    apply le_antisymm
    · apply Finset.le_inf
      intro l hl
      have hnot : ¬ w l < v := by
        intro hltv
        exact Finset.mem_compl.mp hl (hSt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltv⟩))
      exact_mod_cast Nat.le_of_not_gt hnot
    · apply (Finset.inf_le_iff (show (v : WithTop ℕ) < ⊤ by simp)).mpr
      refine ⟨k, Finset.mem_compl.mpr hkt, ?_⟩
      exact_mod_cast (Finset.mem_filter.mp hkE).2

theorem cutoff_mono {n : ℕ} (x : Pos → Fin (n + 1)) {u v : ℕ} (h : u ≤ v) :
    cutoff x u ⊆ cutoff x v := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h⟩

theorem cutoff_zero {n : ℕ} (x : Pos → Fin (n + 1)) : cutoff x 0 = ∅ := by
  simp [cutoff]

theorem cutoff_eq_univ {n : ℕ} (x : Pos → Fin (n + 1)) {v : ℕ} (h : n + 1 ≤ v) :
    cutoff x v = Finset.univ := by
  apply Finset.filter_eq_self.mpr
  intro i _
  exact lt_of_lt_of_le (x i).isLt h

theorem step_refl (S : State) : Step S S := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro s hh
  omega

theorem cutoff_inter_window {n : ℕ} (x : Pos → Fin (n + 1)) (v : ℕ) (s : Fin 7) :
    cutoff x v ∩ windowSet s =
      (Finset.univ.filter fun k => window x s k < v).image (windowPos s) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hxi, hwi⟩ := Finset.mem_inter.mp hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwi
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (Finset.mem_filter.mp hxi).2
  · intro hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

theorem windowCount_cutoff {n : ℕ} (x : Pos → Fin (n + 1)) (v : ℕ) (s : Fin 7) :
    windowCount s (cutoff x v) = (Finset.univ.filter fun k => window x s k < v).card := by
  rw [windowCount, cutoff_inter_window, Finset.card_image_of_injective _ (windowPos_injective s)]

theorem windowCount_cutoff_succ {n : ℕ} (x : Pos → Fin (n + 1)) (v : ℕ) (s : Fin 7) :
    windowCount s (cutoff x (v + 1)) = (Finset.univ.filter fun k => window x s k ≤ v).card := by
  simp only [windowCount_cutoff, Nat.lt_succ_iff]

theorem good_iff_steps_all {n : ℕ} (x : Pos → Fin (n + 1)) :
    (∀ s : Fin 7, ¬ MaxPairEqMinRest (window x s)) ↔
      ∀ v : ℕ, Step (cutoff x v) (cutoff x (v + 1)) := by
  constructor
  · intro hx v
    refine ⟨cutoff_mono x (Nat.le_succ _), ?_⟩
    intro s hs
    apply hx s
    apply (bad_iff_level _).mpr
    exact ⟨v, by simpa only [windowCount_cutoff] using hs.1,
      by simpa only [windowCount_cutoff_succ] using hs.2⟩
  · intro hx s hs
    obtain ⟨v, hv, hw⟩ := (bad_iff_level _).mp hs
    apply (hx v).2 s
    exact ⟨by simpa only [windowCount_cutoff] using hv,
      by simpa only [windowCount_cutoff_succ] using hw⟩

theorem good_iff_steps {n : ℕ} (x : Pos → Fin (n + 1)) :
    (∀ s : Fin 7, ¬ MaxPairEqMinRest (window x s)) ↔
      ∀ v : Fin (n + 1), Step (cutoff x v.val) (cutoff x (v.val + 1)) := by
  rw [good_iff_steps_all]
  constructor
  · intro hx v
    exact hx v.val
  · intro hx v
    by_cases hv : v < n + 1
    · exact hx ⟨v, hv⟩
    · have hv' : n + 1 ≤ v := by omega
      rw [cutoff_eq_univ x hv', cutoff_eq_univ x (by omega : n + 1 ≤ v + 1)]
      exact step_refl _

end A249967Proof

end

/- Chains. -/
section

namespace A249967Proof

open OMA.S_oeis_a249967

def GoodArray (n : ℕ) := {x : Pos → Fin (n + 1) //
  ∀ s : Fin 7, ¬ MaxPairEqMinRest (window x s)}

def Chain (n : ℕ) := {c : Fin (n + 2) → State //
  c 0 = ∅ ∧ c (Fin.last (n + 1)) = Finset.univ ∧
    ∀ k : Fin (n + 1), Step (c k.castSucc) (c k.succ)}

noncomputable def chainCount (n : ℕ) : ℕ := Nat.card (Chain n)

def arrayToChain {n : ℕ} (x : GoodArray n) : Chain n :=
  ⟨fun k => cutoff x.val k.val, cutoff_zero _, cutoff_eq_univ _ le_rfl,
    (good_iff_steps _).mp x.property⟩

theorem chain_monotone {n : ℕ} (c : Chain n) : Monotone c.val := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact (c.property.2.2 i).1

theorem cutoff_injective {n : ℕ} :
    Function.Injective (fun x : Pos → Fin (n + 1) => fun k : Fin (n + 2) => cutoff x k.val) := by
  intro x y h
  funext i
  apply Fin.ext
  have hx := (x i).isLt
  have hy := (y i).isLt
  have hxy : (x i).val ≤ (y i).val := by
    by_contra hh
    let k : Fin (n + 2) := ⟨(y i).val + 1, by omega⟩
    have hm : i ∈ cutoff y k.val := by simp [cutoff, k]
    have he : cutoff x k.val = cutoff y k.val := congrFun h k
    rw [← he] at hm
    have := (Finset.mem_filter.mp hm).2
    dsimp [k] at this
    omega
  have hyx : (y i).val ≤ (x i).val := by
    by_contra hh
    let k : Fin (n + 2) := ⟨(x i).val + 1, by omega⟩
    have hm : i ∈ cutoff x k.val := by simp [cutoff, k]
    have he : cutoff x k.val = cutoff y k.val := congrFun h k
    rw [he] at hm
    have := (Finset.mem_filter.mp hm).2
    dsimp [k] at this
    omega
  omega

theorem arrayToChain_injective {n : ℕ} : Function.Injective (@arrayToChain n) := by
  intro x y h
  apply Subtype.ext
  apply cutoff_injective
  exact congrArg Subtype.val h

theorem exists_entry {n : ℕ} (c : Chain n) (i : Pos) :
    ∃ k : ℕ, ∃ hk : k < n + 2, i ∈ c.val ⟨k, hk⟩ := by
  refine ⟨n + 1, by omega, ?_⟩
  change i ∈ c.val (Fin.last (n + 1))
  rw [c.property.2.1]
  exact Finset.mem_univ _

noncomputable def entry {n : ℕ} (c : Chain n) (i : Pos) : ℕ :=
  Nat.find (exists_entry c i)

theorem entry_spec {n : ℕ} (c : Chain n) (i : Pos) :
    ∃ hk : entry c i < n + 2, i ∈ c.val ⟨entry c i, hk⟩ :=
  Nat.find_spec (exists_entry c i)

theorem entry_pos {n : ℕ} (c : Chain n) (i : Pos) : 0 < entry c i := by
  obtain ⟨hk, hi⟩ := entry_spec c i
  by_contra hh
  have he : entry c i = 0 := by omega
  have hc : (⟨entry c i, hk⟩ : Fin (n + 2)) = 0 := Fin.ext he
  rw [hc, c.property.1] at hi
  simpa using hi

theorem entry_le_iff {n : ℕ} (c : Chain n) (i : Pos) (k : Fin (n + 2)) :
    entry c i ≤ k.val ↔ i ∈ c.val k := by
  constructor
  · intro h
    obtain ⟨hk, hi⟩ := entry_spec c i
    exact chain_monotone c (show (⟨entry c i, hk⟩ : Fin (n + 2)) ≤ k from h) hi
  · intro h
    exact Nat.find_min' (exists_entry c i) ⟨k.isLt, h⟩

noncomputable def chainArray {n : ℕ} (c : Chain n) : Pos → Fin (n + 1) :=
  fun i => ⟨entry c i - 1, by
    have hp := entry_pos c i
    obtain ⟨hk, _⟩ := entry_spec c i
    omega⟩

theorem cutoff_chainArray {n : ℕ} (c : Chain n) (k : Fin (n + 2)) :
    cutoff (chainArray c) k.val = c.val k := by
  ext i
  change (i ∈ Finset.univ.filter (fun j => (chainArray c j).val < k.val)) ↔ i ∈ c.val k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change entry c i - 1 < k.val ↔ i ∈ c.val k
  rw [← entry_le_iff]
  have hp := entry_pos c i
  omega

theorem chainArray_good {n : ℕ} (c : Chain n) :
    ∀ s : Fin 7, ¬ MaxPairEqMinRest (window (chainArray c) s) := by
  apply (good_iff_steps _).mpr
  intro k
  have h1 := cutoff_chainArray c k.castSucc
  have h2 := cutoff_chainArray c k.succ
  change cutoff (chainArray c) k.val = _ at h1
  change cutoff (chainArray c) (k.val + 1) = _ at h2
  rw [h1, h2]
  exact c.property.2.2 k

theorem arrayToChain_surjective {n : ℕ} : Function.Surjective (@arrayToChain n) := by
  intro c
  refine ⟨⟨chainArray c, chainArray_good c⟩, ?_⟩
  apply Subtype.ext
  funext k
  exact cutoff_chainArray c k

noncomputable def arrayChainEquiv (n : ℕ) : GoodArray n ≃ Chain n :=
  Equiv.ofBijective arrayToChain ⟨arrayToChain_injective, arrayToChain_surjective⟩

theorem a_eq_chainCount (n : ℕ) : a n = chainCount n := by
  classical
  have h : a n = Nat.card (GoodArray n) := by
    simp [a, GoodArray, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h]
  exact Nat.card_congr (arrayChainEquiv n)

end A249967Proof

end

/- Transfer. -/
section

namespace A249967Proof

open scoped BigOperators

instance (S T : State) : Decidable (Step S T) := by
  unfold Step
  infer_instance

def statePaths : ℕ → State → ℕ
  | 0, S => if S = Finset.univ then 1 else 0
  | m + 1, S => ∑ T : State, if Step S T then statePaths m T else 0

def WalkOK : (m : ℕ) → State → (Fin m → State) → Prop
  | 0, S, _ => S = Finset.univ
  | m + 1, S, w => Step S (w 0) ∧ WalkOK m (w 0) (Fin.tail w)

noncomputable def walkCount (m : ℕ) (S : State) : ℕ :=
  Nat.card {w : Fin m → State // WalkOK m S w}

def prepend {m : ℕ} (S : State) (w : Fin m → State) : Fin (m + 1) → State := Fin.cons S w

theorem card_words_succ {A : Type*} [Fintype A] (n : ℕ)
    (P : (Fin (n + 1) → A) → Prop) :
    Nat.card {w : Fin (n + 1) → A // P w} =
      ∑ a : A, Nat.card {v : Fin n → A // P (Fin.cons a v)} := by
  classical
  calc
    _ = Nat.card {p : A × (Fin n → A) // P (Fin.cons p.1 p.2)} :=
      Nat.card_congr ((Fin.consEquiv (fun _ : Fin (n + 1) => A)).symm.subtypeEquiv
        (by intro w; simp [Fin.consEquiv]))
    _ = Nat.card (Σ a : A, {v : Fin n → A // P (Fin.cons a v)}) :=
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a v => P (Fin.cons a v)))
    _ = _ := Nat.card_sigma

theorem walkCount_zero (S : State) : walkCount 0 S = if S = Finset.univ then 1 else 0 := by
  classical
  by_cases h : S = Finset.univ
  · simp [walkCount, WalkOK, h, Nat.card_eq_fintype_card]
  · simp [walkCount, WalkOK, h, Nat.card_eq_fintype_card]

theorem walkCount_succ (m : ℕ) (S : State) :
    walkCount (m + 1) S = ∑ T : State, if Step S T then walkCount m T else 0 := by
  classical
  unfold walkCount
  rw [card_words_succ]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : Step S T
  · simp [WalkOK, h]
  · simp [WalkOK, h, Nat.card_eq_fintype_card]

theorem walkCount_eq_statePaths (m : ℕ) (S : State) : walkCount m S = statePaths m S := by
  induction m generalizing S with
  | zero => exact walkCount_zero S
  | succ m ih =>
    rw [walkCount_succ, statePaths]
    simp only [ih]

theorem walkOK_iff_chain : ∀ (m : ℕ) (S : State) (w : Fin m → State),
    WalkOK m S w ↔
      prepend S w (Fin.last m) = Finset.univ ∧
        ∀ k : Fin m, Step (prepend S w k.castSucc) (prepend S w k.succ) := by
  intro m
  induction m with
  | zero => intro S w; simp [WalkOK, prepend]
  | succ m ih =>
    intro S w
    obtain ⟨T, v, rfl⟩ := Fin.exists_cons w
    rw [WalkOK, Fin.cons_zero, Fin.tail_cons, ih]
    simp only [prepend, Fin.cons_last, Fin.forall_fin_succ, Fin.castSucc_zero, Fin.cons_zero,
      Fin.cons_succ, Fin.castSucc_succ]
    tauto

noncomputable def chainWalkEquiv (n : ℕ) : Chain n ≃
    {w : Fin (n + 1) → State // WalkOK (n + 1) ∅ w} where
  toFun c := ⟨Fin.tail c.val, by
    apply (walkOK_iff_chain _ _ _).mpr
    have hc : prepend (∅ : State) (Fin.tail c.val) = c.val := by
      simpa only [prepend, c.property.1] using Fin.cons_self_tail c.val
    rw [hc]
    exact c.property.2⟩
  invFun w := ⟨prepend ∅ w.val, Fin.cons_zero _ _, (walkOK_iff_chain _ _ _).mp w.property⟩
  left_inv c := by
    apply Subtype.ext
    change Fin.cons (∅ : State) (Fin.tail c.val) = c.val
    simpa only [c.property.1] using Fin.cons_self_tail c.val
  right_inv w := by
    apply Subtype.ext
    change Fin.tail (prepend (∅ : State) w.val) = w.val
    funext i
    rfl

theorem chainCount_eq_statePaths (n : ℕ) : chainCount n = statePaths (n + 1) ∅ := by
  calc
    chainCount n = walkCount (n + 1) ∅ := Nat.card_congr (chainWalkEquiv n)
    _ = _ := walkCount_eq_statePaths _ _

theorem a_eq_statePaths (n : ℕ) : OMA.S_oeis_a249967.a n = statePaths (n + 1) ∅ := by
  rw [a_eq_chainCount, chainCount_eq_statePaths]

end A249967Proof

end

/- Codes. -/
section

namespace A249967Proof

open scoped BigOperators

def encode (S : State) : ℕ := ∑ i ∈ S, 2 ^ i.val

def decode (m : ℕ) : State := Finset.univ.filter fun i => m.testBit i.val

lemma encode_lt (S : State) : encode S < 4096 := by
  have h : encode S ≤ ∑ i : Fin 12, 2 ^ i.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (by intros; exact Nat.zero_le _)
  have hc : (∑ i : Fin 12, 2 ^ i.val) = 4095 := by decide +kernel
  omega

lemma decode_encode (S : State) : decode (encode S) = S := by
  let T : Finset ℕ := S.image Fin.val
  have hsum : encode S = ∑ i ∈ T, 2 ^ i := by
    simp only [T, Finset.sum_image, Fin.val_injective.injOn, encode]
  have hbits : (encode S).bitIndices.toFinset = T := by
    rw [hsum, Finset.toFinset_bitIndices_sum_two_pow]
  ext i
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, hbits]
  change i.val ∈ S.image Fin.val ↔ i ∈ S
  constructor
  · intro h
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
    exact (Fin.ext heq : a = i) ▸ ha
  · intro h
    exact Finset.mem_image.mpr ⟨i, h, rfl⟩

lemma decode_surjective : ∀ S : State, ∃ m : Fin 4096, decode m.val = S := by
  intro S
  exact ⟨⟨encode S, encode_lt S⟩, decode_encode S⟩

end A249967Proof

end

/- Next. -/
section

namespace A249967Proof

instance stepDecidable (S T : State) : Decidable (Step S T) := by
  unfold Step
  infer_instance

def addEmbedding (S : State) :
    {D : State // D ∈ Sᶜ.powerset} ↪ State where
  toFun D := S ∪ D.val
  inj' := by
    intro D E h
    change S ∪ D.val = S ∪ E.val at h
    apply Subtype.ext
    have hd := Finset.mem_powerset.mp D.property
    have he := Finset.mem_powerset.mp E.property
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have hu : i ∈ S ∪ E.val := h ▸ Finset.mem_union_right S hi
      rcases Finset.mem_union.mp hu with hs | hi'
      · exact False.elim (Finset.mem_compl.mp (hd hi) hs)
      · exact hi'
    · intro hi
      have hu : i ∈ S ∪ D.val := h.symm ▸ Finset.mem_union_right S hi
      rcases Finset.mem_union.mp hu with hs | hi'
      · exact False.elim (Finset.mem_compl.mp (he hi) hs)
      · exact hi'

def strictNext (S : State) : Finset State :=
  (Sᶜ.powerset.attach.map (addEmbedding S)).filter fun T => T ≠ S ∧ Step S T

lemma mem_strictNext {S T : State} : T ∈ strictNext S ↔ T ≠ S ∧ Step S T := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_, h⟩
    have hd : T \ S ∈ Sᶜ.powerset := by
      apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    apply Finset.mem_map.mpr
    refine ⟨⟨T \ S, hd⟩, Finset.mem_attach _ _, ?_⟩
    exact Finset.union_sdiff_of_subset h.2.1

end A249967Proof

end

/- FastNext. -/
section

namespace A249967Proof

/-- The nonempty part of the complement powerset, mapped to strict supersets. -/
def addNonemptyEmbedding (S : State) :
    {D : State // D ∈ Sᶜ.powerset.erase ∅} ↪ State where
  toFun D := S ∪ D.val
  inj' := by
    intro D E h
    let D' : {D : State // D ∈ Sᶜ.powerset} :=
      ⟨D.val, (Finset.mem_erase.mp D.property).2⟩
    let E' : {D : State // D ∈ Sᶜ.powerset} :=
      ⟨E.val, (Finset.mem_erase.mp E.property).2⟩
    have hh : addEmbedding S D' = addEmbedding S E' := h
    have he := (addEmbedding S).injective hh
    apply Subtype.ext
    exact congrArg (fun x : {D : State // D ∈ Sᶜ.powerset} => x.val) he

/-- Generate only strict supersets, then test the seven window conditions. -/
def fastStrictNext (S : State) : Finset State :=
  ((Sᶜ.powerset.erase ∅).attach.map (addNonemptyEmbedding S)).filter
    fun T => ∀ s : Fin 7, ¬(windowCount s S < 2 ∧ 2 < windowCount s T)

lemma mem_fastStrictNext {S T : State} :
    T ∈ fastStrictNext S ↔ T ≠ S ∧ Step S T := by
  constructor
  · intro h
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp h
    obtain ⟨D, _, rfl⟩ := Finset.mem_map.mp hm
    change (S ∪ D.val) ≠ S ∧ Step S (S ∪ D.val)
    refine ⟨?_, Finset.subset_union_left, ht⟩
    intro he
    apply (Finset.mem_erase.mp D.property).1
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hs : i ∈ S := he ▸ Finset.mem_union_right S hi
    have hc : i ∈ Sᶜ :=
      Finset.mem_powerset.mp (Finset.mem_erase.mp D.property).2 hi
    exact Finset.mem_compl.mp hc hs
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_, h.2.2⟩
    have hd : T \ S ∈ Sᶜ.powerset.erase ∅ := by
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        have hu := Finset.union_sdiff_of_subset h.2.1
        rw [he, Finset.union_empty] at hu
        exact h.1 hu.symm
      · apply Finset.mem_powerset.mpr
        intro i hi
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    apply Finset.mem_map.mpr
    refine ⟨⟨T \ S, hd⟩, Finset.mem_attach _ _, ?_⟩
    exact Finset.union_sdiff_of_subset h.2.1

lemma fastStrictNext_eq (S : State) : fastStrictNext S = strictNext S := by
  ext T
  rw [mem_fastStrictNext, mem_strictNext]

end A249967Proof

end

/- FastCount. -/
section

namespace A249967Proof

open scoped BigOperators

def codeCount (m : ℕ) (s : Fin 7) : ℕ :=
  (if m.testBit s.val then 1 else 0) +
  (if m.testBit (s.val + 1) then 1 else 0) +
  (if m.testBit (s.val + 2) then 1 else 0) +
  (if m.testBit (s.val + 3) then 1 else 0) +
  (if m.testBit (s.val + 4) then 1 else 0) +
  (if m.testBit (s.val + 5) then 1 else 0)

theorem inter_window_image (S : State) (s : Fin 7) :
    S ∩ windowSet s =
      (Finset.univ.filter fun k => windowPos s k ∈ S).image (windowPos s) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hsi, hwi⟩ := Finset.mem_inter.mp hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwi
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩, rfl⟩
  · intro hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2,
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩

theorem windowCount_eq_sum (s : Fin 7) (S : State) :
    windowCount s S = ∑ k : Fin 6, if windowPos s k ∈ S then 1 else 0 := by
  rw [windowCount, inter_window_image,
    Finset.card_image_of_injective _ (windowPos_injective s)]
  exact (Finset.sum_boole (R := ℕ)
    (fun k : Fin 6 => windowPos s k ∈ S) Finset.univ).symm

theorem windowCount_decode (m : ℕ) (s : Fin 7) :
    windowCount s (decode m) = codeCount m s := by
  rw [windowCount_eq_sum]
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [codeCount, windowPos, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero,
    Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  rfl

theorem codeCount_encode (S : State) (s : Fin 7) :
    codeCount (encode S) s = windowCount s S := by
  rw [← windowCount_decode, decode_encode]

end A249967Proof

end

/- FastBits. -/
section

namespace A249967Proof

/-- Force a natural-number code before reusing it in several bit tests. -/
def forceCountCode {α : Sort*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[simp] lemma forceCountCode_eq {α : Sort*} (n : ℕ) (f : ℕ → α) :
    forceCountCode n f = f n := by
  cases n <;> rfl

/-- Strict supersets with each window test evaluated on their binary codes. -/
def bitStrictNext (S : State) : Finset State :=
  forceCountCode (encode S) fun m =>
    ((Sᶜ.powerset.erase ∅).attach.map (addNonemptyEmbedding S)).filter
      fun T => forceCountCode (encode T) fun n =>
        decide (∀ s : Fin 7, ¬(codeCount m s < 2 ∧ 2 < codeCount n s))

lemma bitStrictNext_eq_fast (S : State) : bitStrictNext S = fastStrictNext S := by
  simp only [bitStrictNext, fastStrictNext, forceCountCode_eq, decide_eq_true_eq,
    codeCount_encode]

lemma bitStrictNext_eq (S : State) : bitStrictNext S = strictNext S := by
  rw [bitStrictNext_eq_fast, fastStrictNext_eq]

end A249967Proof

end

/- CodedTargets. -/
section

namespace A249967Proof

/-- Compute each candidate's code once for both its window tests and its output label. -/
def codedStrictTargets {α : Type*} (f : ℕ → α) (S : State) : Multiset α :=
  forceCountCode (encode S) fun m =>
    ((Sᶜ.powerset.erase ∅).attach.map (addNonemptyEmbedding S)).val.filterMap
      fun T => forceCountCode (encode T) fun n =>
        if ∀ s : Fin 7, ¬(codeCount m s < 2 ∧ 2 < codeCount n s)
        then some (f n) else none

lemma codedStrictTargets_eq {α : Type*} (f : ℕ → α) (S : State) :
    codedStrictTargets f S = (strictNext S).val.map (fun T => f (encode T)) := by
  rw [← fastStrictNext_eq]
  simp only [codedStrictTargets, forceCountCode_eq, codeCount_encode]
  rw [← Multiset.map_filter_eq_filterMap]
  rfl

end A249967Proof

end

/- MaskTargets. -/
section

namespace A249967Proof

/-- Binary code of a multiset, used only on subsets in the final application. -/
def codeWeight (s : Multiset Pos) : ℕ :=
  (s.map fun i => 2 ^ i.val).sum

/-- Subset sums of bit weights, without constructing the subsets themselves. -/
def subsetCodeList : List Pos → List ℕ
  | [] => [0]
  | i :: is =>
      let xs := subsetCodeList is
      xs ++ xs.map (fun n => 2 ^ i.val + n)

lemma subsetCodeList_eq (l : List Pos) :
    (subsetCodeList l : Multiset ℕ) = (l : Multiset Pos).powerset.map codeWeight := by
  induction l with
  | nil => simp [subsetCodeList, codeWeight]
  | cons i l ih =>
    change (subsetCodeList l : Multiset ℕ) +
      (subsetCodeList l : Multiset ℕ).map (fun n => 2 ^ i.val + n) =
      (i ::ₘ (l : Multiset Pos)).powerset.map codeWeight
    rw [Multiset.powerset_cons, Multiset.map_add]
    simp only [ih, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro s hs
    simp [codeWeight]

/-- A direct numeric implementation of the codes of all submultisets. -/
def subsetCodes (s : Multiset Pos) : Multiset ℕ :=
  Quot.liftOn s (fun l => (subsetCodeList l : Multiset ℕ)) fun l₁ l₂ h => by
    rw [subsetCodeList_eq, subsetCodeList_eq]
    exact congrArg (fun t : Multiset Pos => t.powerset.map codeWeight)
      (Multiset.coe_eq_coe.mpr h)

lemma subsetCodes_eq (s : Multiset Pos) :
    subsetCodes s = s.powerset.map codeWeight := by
  refine Quot.inductionOn s ?_
  intro l
  exact subsetCodeList_eq l

lemma powerset_codes (S : State) :
    S.powerset.val.map encode = subsetCodes S.val := by
  rw [subsetCodes_eq]
  unfold Finset.powerset
  rw [Multiset.map_pmap]
  exact Multiset.pmap_eq_map _ codeWeight _ _

lemma encode_union_compl (S D : State) (hD : D ⊆ Sᶜ) :
    encode (S ∪ D) = encode S + encode D := by
  apply Finset.sum_union
  apply Finset.disjoint_left.mpr
  intro i hiS hiD
  exact Finset.mem_compl.mp (hD hiD) hiS

lemma candidateCodes_eq (S : State) :
    ((Sᶜ.powerset.erase ∅).attach.map (addNonemptyEmbedding S)).val.map encode =
      ((subsetCodes Sᶜ.val).erase 0).map (fun d => encode S + d) := by
  rw [Finset.map_val, Finset.attach_val, Multiset.map_map]
  change ((Sᶜ.powerset.erase ∅).val.attach.map
    (fun D => encode (S ∪ D.val))) = _
  have hh : ((Sᶜ.powerset.erase ∅).val.attach.map
      (fun D => encode (S ∪ D.val))) =
      (Sᶜ.powerset.erase ∅).val.attach.map
        (fun D => encode S + encode D.val) := by
    apply Multiset.map_congr rfl
    intro D hD
    exact encode_union_compl S D.val
      (Finset.mem_powerset.mp (Finset.mem_erase.mp D.property).2)
  rw [hh, Multiset.attach_map_val' _ (fun D : State => encode S + encode D)]
  change (Sᶜ.powerset.erase ∅).val.map ((fun d => encode S + d) ∘ encode) = _
  rw [← Multiset.map_map, Finset.erase_val,
    Multiset.map_erase_of_mem encode Sᶜ.powerset.val (Finset.empty_mem_powerset Sᶜ), powerset_codes]
  rfl

/-- Evaluate transitions using only natural-number masks after listing the missing bits. -/
def maskStrictTargets {α : Type*} (f : ℕ → α) (S : State) : Multiset α :=
  forceCountCode (encode S) fun m =>
    ((subsetCodes Sᶜ.val).erase 0).filterMap fun d =>
      forceCountCode (m + d) fun n =>
        if ∀ s : Fin 7, ¬(codeCount m s < 2 ∧ 2 < codeCount n s)
        then some (f n) else none

lemma maskStrictTargets_eq_coded {α : Type*} (f : ℕ → α) (S : State) :
    maskStrictTargets f S = codedStrictTargets f S := by
  simp only [maskStrictTargets, codedStrictTargets, forceCountCode_eq]
  let p : ℕ → Option α := fun n =>
    if ∀ s : Fin 7, ¬(codeCount (encode S) s < 2 ∧ 2 < codeCount n s)
    then some (f n) else none
  change ((subsetCodes Sᶜ.val).erase 0).filterMap (fun d => p (encode S + d)) =
    ((Sᶜ.powerset.erase ∅).attach.map (addNonemptyEmbedding S)).val.filterMap
      (fun T => p (encode T))
  calc
    _ = (((subsetCodes Sᶜ.val).erase 0).map (fun d => encode S + d)).filterMap p :=
      (Multiset.filterMap_map _ p _).symm
    _ = (((Sᶜ.powerset.erase ∅).attach.map (addNonemptyEmbedding S)).val.map
        encode).filterMap p := by rw [candidateCodes_eq]
    _ = _ := Multiset.filterMap_map _ _ _

lemma maskStrictTargets_eq {α : Type*} (f : ℕ → α) (S : State) :
    maskStrictTargets f S = (strictNext S).val.map (fun T => f (encode T)) := by
  rw [maskStrictTargets_eq_coded, codedStrictTargets_eq]

end A249967Proof

end

/- WindowMask. -/
section

/- This optional refinement is not imported by the current certificate. -/
namespace A249967Proof

/-- The six consecutive bits belonging to one window. -/
def windowCode (m : ℕ) (s : Fin 7) : ℕ := (m >>> s.val) % 64

lemma codeCount_windowCode (m : ℕ) (s : Fin 7) :
    codeCount (windowCode m s) 0 = codeCount m s := by
  have hb (i : ℕ) (hi : i < 6) :
      ((m >>> s.val) % 64).testBit i = m.testBit (s.val + i) := by
    rw [show (64 : ℕ) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    simp only [hi, decide_true, Bool.true_and]
  simp only [codeCount, windowCode, Fin.val_zero, Nat.zero_add,
    hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
    hb 3 (by decide), hb 4 (by decide), hb 5 (by decide), Nat.add_zero]

/-- Bit `i` is set exactly when the six-bit number `i` has at most two set bits. -/
def smallWindowMask : ℕ := 282673290876799

lemma smallWindowMask_table : ∀ i : Fin 64,
    smallWindowMask.testBit i.val = true ↔ codeCount i.val 0 ≤ 2 := by
  decide +kernel

abbrev smallWindow (m : ℕ) (s : Fin 7) : Prop :=
  smallWindowMask.testBit (windowCode m s) = true

lemma smallWindow_iff (m : ℕ) (s : Fin 7) :
    smallWindow m s ↔ codeCount m s ≤ 2 := by
  have h := smallWindowMask_table
    ⟨windowCode m s, Nat.mod_lt _ (by decide)⟩
  simpa only [codeCount_windowCode] using h

abbrev fastMaskCondition (m n : ℕ) : Prop :=
  ∀ s : Fin 7, codeCount m s < 2 → smallWindow n s

lemma fastMaskCondition_iff (m n : ℕ) :
    fastMaskCondition m n ↔
      ∀ s : Fin 7, ¬(codeCount m s < 2 ∧ 2 < codeCount n s) := by
  simp only [fastMaskCondition, smallWindow_iff]
  constructor
  · intro h s hs
    exact Nat.not_lt_of_ge (h s hs.1) hs.2
  · intro h s hs
    exact Nat.le_of_not_gt (fun hn => h s ⟨hs, hn⟩)

/-- The same transition multiset with the target window bound read from one bit. -/
def windowMaskTargets {α : Type*} (f : ℕ → α) (S : State) : Multiset α :=
  forceCountCode (encode S) fun m =>
    ((subsetCodes Sᶜ.val).erase 0).filterMap fun d =>
      forceCountCode (m + d) fun n =>
        if fastMaskCondition m n then some (f n) else none

lemma windowMaskTargets_eq {α : Type*} (f : ℕ → α) (S : State) :
    windowMaskTargets f S = maskStrictTargets f S := by
  simp only [windowMaskTargets, maskStrictTargets, fastMaskCondition_iff]

end A249967Proof

end

/- Sort. -/
section

namespace A249967Proof

def mergeFuel {α : Type*} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
      if le x y then x :: mergeFuel le n xs (y :: ys)
      else y :: mergeFuel le n (x :: xs) ys

theorem mergeFuel_eq {α : Type*} (le : α → α → Bool) :
    ∀ n (xs ys : List α), xs.length + ys.length ≤ n →
      mergeFuel le n xs ys = List.merge xs ys le := by
  intro n
  induction n with
  | zero =>
    intro xs ys h
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs; subst ys
    simp [mergeFuel]
  | succ n ih =>
    intro xs ys h
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel, List.cons_merge_cons]
        split
        · congr 1
          apply ih
          simp only [List.length_cons] at h ⊢
          omega
        · congr 1
          apply ih
          simp only [List.length_cons] at h ⊢
          omega

def sortFuel {α : Type*} (le : α → α → Bool) : ℕ → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, xs@(_ :: _ :: _) =>
      let k := (xs.length + 1) / 2
      let left := sortFuel le n (xs.take k)
      let right := sortFuel le n (xs.drop k)
      mergeFuel le xs.length left right

theorem sortFuel_eq {α : Type*} (le : α → α → Bool) :
    ∀ n (xs : List α), xs.length ≤ n →
      sortFuel le n xs = List.mergeSort xs le := by
  intro n
  induction n with
  | zero =>
    intro xs h
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [sortFuel]
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => simp [sortFuel]
    | cons x xs =>
      cases xs with
      | nil => simp [sortFuel]
      | cons y xs =>
        have hl : ((x :: y :: xs).take (((x :: y :: xs).length + 1) / 2)).length ≤ n := by
          simp only [List.length_take, List.length_cons] at h ⊢
          omega
        have hr : ((x :: y :: xs).drop (((x :: y :: xs).length + 1) / 2)).length ≤ n := by
          simp only [List.length_drop, List.length_cons] at h ⊢
          omega
        rw [sortFuel, ih _ hl, ih _ hr, List.mergeSort]
        simp only [List.MergeSort.Internal.splitInTwo_fst,
          List.MergeSort.Internal.splitInTwo_snd]
        apply mergeFuel_eq
        simp only [List.length_mergeSort, List.length_take, List.length_drop]
        omega

def kernelListSort {α : Type*} [LinearOrder α] (l : List α) : List α :=
  sortFuel (fun a b => decide (a ≤ b)) l.length l

theorem kernelListSort_perm {α : Type*} [LinearOrder α] (l : List α) :
    List.Perm (kernelListSort l) l := by
  rw [kernelListSort, sortFuel_eq _ _ _ (Nat.le_refl _)]
  exact List.mergeSort_perm _ _

theorem kernelListSort_pairwise {α : Type*} [LinearOrder α] (l : List α) :
    (kernelListSort l).Pairwise (· ≤ ·) := by
  rw [kernelListSort, sortFuel_eq _ _ _ (Nat.le_refl _)]
  exact List.pairwise_mergeSort' _ _

def kernelSort {α : Type*} [LinearOrder α] (s : Multiset α) : List α :=
  Quot.liftOn s kernelListSort fun l₁ l₂ h =>
    ((kernelListSort_perm l₁).trans
      (h.trans (kernelListSort_perm l₂).symm)).eq_of_pairwise'
        (kernelListSort_pairwise l₁) (kernelListSort_pairwise l₂)

theorem kernelSort_coe {α : Type*} [LinearOrder α] (l : List α) :
    kernelSort (l : Multiset α) = kernelListSort l := rfl

theorem kernelSort_eq {α : Type*} [LinearOrder α] (s : Multiset α) :
    (kernelSort s : Multiset α) = s := by
  refine Quot.inductionOn s ?_
  intro l
  exact Quot.sound (kernelListSort_perm l)

end A249967Proof

end

/- Force. -/
section

namespace A249967Proof

/-- Realize the list spine before supplying it to a function that traverses it repeatedly. -/
def forceLabelList {α β : Type*} : List α → (List α → β) → β
  | [], f => f []
  | x :: xs, f => forceLabelList xs (fun ys => f (x :: ys))

@[simp] lemma forceLabelList_eq {α β : Type*} (xs : List α) (f : List α → β) :
    forceLabelList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

def forcedKernelSort {α : Type*} [LinearOrder α] (s : Multiset α) : List α :=
  Quot.liftOn s (fun l => forceLabelList l kernelListSort) fun l₁ l₂ h => by
    simp only [forceLabelList_eq]
    exact ((kernelListSort_perm l₁).trans
      (h.trans (kernelListSort_perm l₂).symm)).eq_of_pairwise'
        (kernelListSort_pairwise l₁) (kernelListSort_pairwise l₂)

lemma forcedKernelSort_eq {α : Type*} [LinearOrder α] (s : Multiset α) :
    forcedKernelSort s = kernelSort s := by
  refine Quot.inductionOn s ?_
  intro l
  exact forceLabelList_eq l _

lemma forcedKernelSort_coe {α : Type*} [LinearOrder α] (s : Multiset α) :
    (forcedKernelSort s : Multiset α) = s := by
  rw [forcedKernelSort_eq, kernelSort_eq]

end A249967Proof

end

/- Table. -/
section

namespace A249967Proof

/-- Classes with the same acceptance value and strict continuation counts. -/
abbrev Q := Fin 117

set_option maxHeartbeats 10000000 in
def classCode (i : ℕ) : Q := (if i < 2048 then (if i < 1024 then (if i < 512 then (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 116 else 110) else (if i < 3 then 111 else 79)) else (if i < 6 then (if i < 5 then 112 else 80) else (if i < 7 then 81 else 44))) else (if i < 12 then (if i < 10 then (if i < 9 then 113 else 82) else (if i < 11 then 83 else 45)) else (if i < 14 then (if i < 13 then 84 else 46) else (if i < 15 then 46 else 23)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 114 else 85) else (if i < 19 then 86 else 47)) else (if i < 22 then (if i < 21 then 87 else 48) else (if i < 23 then 48 else 24))) else (if i < 28 then (if i < 26 then (if i < 25 then 88 else 49) else (if i < 27 then 49 else 25)) else (if i < 30 then (if i < 29 then 49 else 25) else (if i < 31 then 25 else 12))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 115 else 89) else (if i < 35 then 90 else 50)) else (if i < 38 then (if i < 37 then 91 else 51) else (if i < 39 then 51 else 26))) else (if i < 44 then (if i < 42 then (if i < 41 then 92 else 52) else (if i < 43 then 52 else 27)) else (if i < 46 then (if i < 45 then 52 else 27) else (if i < 47 then 27 else 13)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 93 else 53) else (if i < 51 then 53 else 28)) else (if i < 54 then (if i < 53 then 53 else 28) else (if i < 55 then 28 else 14))) else (if i < 60 then (if i < 58 then (if i < 57 then 53 else 28) else (if i < 59 then 28 else 14)) else (if i < 62 then (if i < 61 then 28 else 14) else (if i < 63 then 14 else 7)))))) else (if i < 96 then (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 115 else 94) else (if i < 67 then 94 else 54)) else (if i < 70 then (if i < 69 then 95 else 55) else (if i < 71 then 55 else 29))) else (if i < 76 then (if i < 74 then (if i < 73 then 96 else 56) else (if i < 75 then 56 else 30)) else (if i < 78 then (if i < 77 then 56 else 30) else (if i < 79 then 30 else 15)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 97 else 57) else (if i < 83 then 57 else 31)) else (if i < 86 then (if i < 85 then 57 else 31) else (if i < 87 then 31 else 16))) else (if i < 92 then (if i < 90 then (if i < 89 then 57 else 31) else (if i < 91 then 31 else 16)) else (if i < 94 then (if i < 93 then 31 else 16) else (if i < 95 then 16 else 8))))) else (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 98 else 58) else (if i < 99 then 58 else 32)) else (if i < 102 then (if i < 101 then 58 else 32) else (if i < 103 then 32 else 17))) else (if i < 108 then (if i < 106 then (if i < 105 then 58 else 32) else (if i < 107 then 32 else 17)) else (if i < 110 then (if i < 109 then 32 else 17) else (if i < 111 then 17 else 9)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 58 else 32) else (if i < 115 then 32 else 17)) else (if i < 118 then (if i < 117 then 32 else 17) else (if i < 119 then 17 else 9))) else (if i < 124 then (if i < 122 then (if i < 121 then 32 else 17) else (if i < 123 then 17 else 9)) else (if i < 126 then (if i < 125 then 17 else 9) else (if i < 127 then 9 else 5))))))) else (if i < 192 then (if i < 160 then (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 114 else 99) else (if i < 131 then 94 else 54)) else (if i < 134 then (if i < 133 then 94 else 54) else (if i < 135 then 55 else 29))) else (if i < 140 then (if i < 138 then (if i < 137 then 100 else 59) else (if i < 139 then 56 else 30)) else (if i < 142 then (if i < 141 then 56 else 30) else (if i < 143 then 30 else 15)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 101 else 60) else (if i < 147 then 57 else 31)) else (if i < 150 then (if i < 149 then 57 else 31) else (if i < 151 then 31 else 16))) else (if i < 156 then (if i < 154 then (if i < 153 then 57 else 31) else (if i < 155 then 31 else 16)) else (if i < 158 then (if i < 157 then 31 else 16) else (if i < 159 then 16 else 8))))) else (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 97 else 61) else (if i < 163 then 58 else 32)) else (if i < 166 then (if i < 165 then 58 else 32) else (if i < 167 then 32 else 17))) else (if i < 172 then (if i < 170 then (if i < 169 then 58 else 32) else (if i < 171 then 32 else 17)) else (if i < 174 then (if i < 173 then 32 else 17) else (if i < 175 then 17 else 9)))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 58 else 32) else (if i < 179 then 32 else 17)) else (if i < 182 then (if i < 181 then 32 else 17) else (if i < 183 then 17 else 9))) else (if i < 188 then (if i < 186 then (if i < 185 then 32 else 17) else (if i < 187 then 17 else 9)) else (if i < 190 then (if i < 189 then 17 else 9) else (if i < 191 then 9 else 5)))))) else (if i < 224 then (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 93 else 58) else (if i < 195 then 58 else 33)) else (if i < 198 then (if i < 197 then 58 else 33) else (if i < 199 then 33 else 18))) else (if i < 204 then (if i < 202 then (if i < 201 then 58 else 33) else (if i < 203 then 33 else 18)) else (if i < 206 then (if i < 205 then 33 else 18) else (if i < 207 then 18 else 10)))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 58 else 33) else (if i < 211 then 33 else 18)) else (if i < 214 then (if i < 213 then 33 else 18) else (if i < 215 then 18 else 10))) else (if i < 220 then (if i < 218 then (if i < 217 then 33 else 18) else (if i < 219 then 18 else 10)) else (if i < 222 then (if i < 221 then 18 else 10) else (if i < 223 then 10 else 6))))) else (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 58 else 33) else (if i < 227 then 33 else 18)) else (if i < 230 then (if i < 229 then 33 else 18) else (if i < 231 then 18 else 10))) else (if i < 236 then (if i < 234 then (if i < 233 then 33 else 18) else (if i < 235 then 18 else 10)) else (if i < 238 then (if i < 237 then 18 else 10) else (if i < 239 then 10 else 6)))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 33 else 18) else (if i < 243 then 18 else 10)) else (if i < 246 then (if i < 245 then 18 else 10) else (if i < 247 then 10 else 6))) else (if i < 252 then (if i < 250 then (if i < 249 then 18 else 10) else (if i < 251 then 10 else 6)) else (if i < 254 then (if i < 253 then 10 else 6) else (if i < 255 then 6 else 4)))))))) else (if i < 384 then (if i < 320 then (if i < 288 then (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 113 else 102) else (if i < 259 then 103 else 62)) else (if i < 262 then (if i < 261 then 94 else 54) else (if i < 263 then 55 else 29))) else (if i < 268 then (if i < 266 then (if i < 265 then 94 else 54) else (if i < 267 then 55 else 29)) else (if i < 270 then (if i < 269 then 56 else 30) else (if i < 271 then 30 else 15)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 100 else 63) else (if i < 275 then 64 else 34)) else (if i < 278 then (if i < 277 then 57 else 31) else (if i < 279 then 31 else 16))) else (if i < 284 then (if i < 282 then (if i < 281 then 57 else 31) else (if i < 283 then 31 else 16)) else (if i < 286 then (if i < 285 then 31 else 16) else (if i < 287 then 16 else 8))))) else (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then 96 else 60) else (if i < 291 then 65 else 35)) else (if i < 294 then (if i < 293 then 58 else 32) else (if i < 295 then 32 else 17))) else (if i < 300 then (if i < 298 then (if i < 297 then 58 else 32) else (if i < 299 then 32 else 17)) else (if i < 302 then (if i < 301 then 32 else 17) else (if i < 303 then 17 else 9)))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 58 else 32) else (if i < 307 then 32 else 17)) else (if i < 310 then (if i < 309 then 32 else 17) else (if i < 311 then 17 else 9))) else (if i < 316 then (if i < 314 then (if i < 313 then 32 else 17) else (if i < 315 then 17 else 9)) else (if i < 318 then (if i < 317 then 17 else 9) else (if i < 319 then 9 else 5)))))) else (if i < 352 then (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then 92 else 57) else (if i < 323 then 57 else 32)) else (if i < 326 then (if i < 325 then 58 else 33) else (if i < 327 then 33 else 18))) else (if i < 332 then (if i < 330 then (if i < 329 then 58 else 33) else (if i < 331 then 33 else 18)) else (if i < 334 then (if i < 333 then 33 else 18) else (if i < 335 then 18 else 10)))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 58 else 33) else (if i < 339 then 33 else 18)) else (if i < 342 then (if i < 341 then 33 else 18) else (if i < 343 then 18 else 10))) else (if i < 348 then (if i < 346 then (if i < 345 then 33 else 18) else (if i < 347 then 18 else 10)) else (if i < 350 then (if i < 349 then 18 else 10) else (if i < 351 then 10 else 6))))) else (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then 58 else 33) else (if i < 355 then 33 else 18)) else (if i < 358 then (if i < 357 then 33 else 18) else (if i < 359 then 18 else 10))) else (if i < 364 then (if i < 362 then (if i < 361 then 33 else 18) else (if i < 363 then 18 else 10)) else (if i < 366 then (if i < 365 then 18 else 10) else (if i < 367 then 10 else 6)))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 33 else 18) else (if i < 371 then 18 else 10)) else (if i < 374 then (if i < 373 then 18 else 10) else (if i < 375 then 10 else 6))) else (if i < 380 then (if i < 378 then (if i < 377 then 18 else 10) else (if i < 379 then 10 else 6)) else (if i < 382 then (if i < 381 then 10 else 6) else (if i < 383 then 6 else 4))))))) else (if i < 448 then (if i < 416 then (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then 88 else 66) else (if i < 387 then 57 else 32)) else (if i < 390 then (if i < 389 then 57 else 32) else (if i < 391 then 33 else 18))) else (if i < 396 then (if i < 394 then (if i < 393 then 57 else 32) else (if i < 395 then 33 else 18)) else (if i < 398 then (if i < 397 then 33 else 18) else (if i < 399 then 18 else 10)))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 57 else 32) else (if i < 403 then 33 else 18)) else (if i < 406 then (if i < 405 then 33 else 18) else (if i < 407 then 18 else 10))) else (if i < 412 then (if i < 410 then (if i < 409 then 33 else 18) else (if i < 411 then 18 else 10)) else (if i < 414 then (if i < 413 then 18 else 10) else (if i < 415 then 10 else 6))))) else (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 57 else 32) else (if i < 419 then 33 else 18)) else (if i < 422 then (if i < 421 then 33 else 18) else (if i < 423 then 18 else 10))) else (if i < 428 then (if i < 426 then (if i < 425 then 33 else 18) else (if i < 427 then 18 else 10)) else (if i < 430 then (if i < 429 then 18 else 10) else (if i < 431 then 10 else 6)))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 33 else 18) else (if i < 435 then 18 else 10)) else (if i < 438 then (if i < 437 then 18 else 10) else (if i < 439 then 10 else 6))) else (if i < 444 then (if i < 442 then (if i < 441 then 18 else 10) else (if i < 443 then 10 else 6)) else (if i < 446 then (if i < 445 then 10 else 6) else (if i < 447 then 6 else 4)))))) else (if i < 480 then (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 53 else 32) else (if i < 451 then 32 else 18)) else (if i < 454 then (if i < 453 then 32 else 18) else (if i < 455 then 18 else 10))) else (if i < 460 then (if i < 458 then (if i < 457 then 32 else 18) else (if i < 459 then 18 else 10)) else (if i < 462 then (if i < 461 then 18 else 10) else (if i < 463 then 10 else 6)))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 32 else 18) else (if i < 467 then 18 else 10)) else (if i < 470 then (if i < 469 then 18 else 10) else (if i < 471 then 10 else 6))) else (if i < 476 then (if i < 474 then (if i < 473 then 18 else 10) else (if i < 475 then 10 else 6)) else (if i < 478 then (if i < 477 then 10 else 6) else (if i < 479 then 6 else 4))))) else (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then 32 else 18) else (if i < 483 then 18 else 10)) else (if i < 486 then (if i < 485 then 18 else 10) else (if i < 487 then 10 else 6))) else (if i < 492 then (if i < 490 then (if i < 489 then 18 else 10) else (if i < 491 then 10 else 6)) else (if i < 494 then (if i < 493 then 10 else 6) else (if i < 495 then 6 else 4)))) else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then 18 else 10) else (if i < 499 then 10 else 6)) else (if i < 502 then (if i < 501 then 10 else 6) else (if i < 503 then 6 else 4))) else (if i < 508 then (if i < 506 then (if i < 505 then 10 else 6) else (if i < 507 then 6 else 4)) else (if i < 510 then (if i < 509 then 6 else 4) else (if i < 511 then 4 else 3))))))))) else (if i < 768 then (if i < 640 then (if i < 576 then (if i < 544 then (if i < 528 then (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then 112 else 104) else (if i < 515 then 105 else 67)) else (if i < 518 then (if i < 517 then 106 else 68) else (if i < 519 then 69 else 36))) else (if i < 524 then (if i < 522 then (if i < 521 then 94 else 54) else (if i < 523 then 55 else 29)) else (if i < 526 then (if i < 525 then 56 else 30) else (if i < 527 then 30 else 15)))) else (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then 94 else 54) else (if i < 531 then 55 else 29)) else (if i < 534 then (if i < 533 then 56 else 30) else (if i < 535 then 30 else 15))) else (if i < 540 then (if i < 538 then (if i < 537 then 57 else 31) else (if i < 539 then 31 else 16)) else (if i < 542 then (if i < 541 then 31 else 16) else (if i < 543 then 16 else 8))))) else (if i < 560 then (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then 95 else 59) else (if i < 547 then 64 else 34)) else (if i < 550 then (if i < 549 then 70 else 37) else (if i < 551 then 37 else 19))) else (if i < 556 then (if i < 554 then (if i < 553 then 58 else 32) else (if i < 555 then 32 else 17)) else (if i < 558 then (if i < 557 then 32 else 17) else (if i < 559 then 17 else 9)))) else (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then 58 else 32) else (if i < 563 then 32 else 17)) else (if i < 566 then (if i < 565 then 32 else 17) else (if i < 567 then 17 else 9))) else (if i < 572 then (if i < 570 then (if i < 569 then 32 else 17) else (if i < 571 then 17 else 9)) else (if i < 574 then (if i < 573 then 17 else 9) else (if i < 575 then 9 else 5)))))) else (if i < 608 then (if i < 592 then (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then 91 else 56) else (if i < 579 then 56 else 31)) else (if i < 582 then (if i < 581 then 70 else 32) else (if i < 583 then 32 else 17))) else (if i < 588 then (if i < 586 then (if i < 585 then 58 else 33) else (if i < 587 then 33 else 18)) else (if i < 590 then (if i < 589 then 33 else 18) else (if i < 591 then 18 else 10)))) else (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then 58 else 33) else (if i < 595 then 33 else 18)) else (if i < 598 then (if i < 597 then 33 else 18) else (if i < 599 then 18 else 10))) else (if i < 604 then (if i < 602 then (if i < 601 then 33 else 18) else (if i < 603 then 18 else 10)) else (if i < 606 then (if i < 605 then 18 else 10) else (if i < 607 then 10 else 6))))) else (if i < 624 then (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then 58 else 33) else (if i < 611 then 33 else 18)) else (if i < 614 then (if i < 613 then 33 else 18) else (if i < 615 then 18 else 10))) else (if i < 620 then (if i < 618 then (if i < 617 then 33 else 18) else (if i < 619 then 18 else 10)) else (if i < 622 then (if i < 621 then 18 else 10) else (if i < 623 then 10 else 6)))) else (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then 33 else 18) else (if i < 627 then 18 else 10)) else (if i < 630 then (if i < 629 then 18 else 10) else (if i < 631 then 10 else 6))) else (if i < 636 then (if i < 634 then (if i < 633 then 18 else 10) else (if i < 635 then 10 else 6)) else (if i < 638 then (if i < 637 then 10 else 6) else (if i < 639 then 6 else 4))))))) else (if i < 704 then (if i < 672 then (if i < 656 then (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then 87 else 71) else (if i < 643 then 56 else 31)) else (if i < 646 then (if i < 645 then 56 else 31) else (if i < 647 then 32 else 17))) else (if i < 652 then (if i < 650 then (if i < 649 then 57 else 32) else (if i < 651 then 33 else 18)) else (if i < 654 then (if i < 653 then 33 else 18) else (if i < 655 then 18 else 10)))) else (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then 57 else 32) else (if i < 659 then 33 else 18)) else (if i < 662 then (if i < 661 then 33 else 18) else (if i < 663 then 18 else 10))) else (if i < 668 then (if i < 666 then (if i < 665 then 33 else 18) else (if i < 667 then 18 else 10)) else (if i < 670 then (if i < 669 then 18 else 10) else (if i < 671 then 10 else 6))))) else (if i < 688 then (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then 57 else 32) else (if i < 675 then 33 else 18)) else (if i < 678 then (if i < 677 then 33 else 18) else (if i < 679 then 18 else 10))) else (if i < 684 then (if i < 682 then (if i < 681 then 33 else 18) else (if i < 683 then 18 else 10)) else (if i < 686 then (if i < 685 then 18 else 10) else (if i < 687 then 10 else 6)))) else (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then 33 else 18) else (if i < 691 then 18 else 10)) else (if i < 694 then (if i < 693 then 18 else 10) else (if i < 695 then 10 else 6))) else (if i < 700 then (if i < 698 then (if i < 697 then 18 else 10) else (if i < 699 then 10 else 6)) else (if i < 702 then (if i < 701 then 10 else 6) else (if i < 703 then 6 else 4)))))) else (if i < 736 then (if i < 720 then (if i < 712 then (if i < 708 then (if i < 706 then (if i < 705 then 53 else 32) else (if i < 707 then 32 else 18)) else (if i < 710 then (if i < 709 then 32 else 18) else (if i < 711 then 18 else 10))) else (if i < 716 then (if i < 714 then (if i < 713 then 32 else 18) else (if i < 715 then 18 else 10)) else (if i < 718 then (if i < 717 then 18 else 10) else (if i < 719 then 10 else 6)))) else (if i < 728 then (if i < 724 then (if i < 722 then (if i < 721 then 32 else 18) else (if i < 723 then 18 else 10)) else (if i < 726 then (if i < 725 then 18 else 10) else (if i < 727 then 10 else 6))) else (if i < 732 then (if i < 730 then (if i < 729 then 18 else 10) else (if i < 731 then 10 else 6)) else (if i < 734 then (if i < 733 then 10 else 6) else (if i < 735 then 6 else 4))))) else (if i < 752 then (if i < 744 then (if i < 740 then (if i < 738 then (if i < 737 then 32 else 18) else (if i < 739 then 18 else 10)) else (if i < 742 then (if i < 741 then 18 else 10) else (if i < 743 then 10 else 6))) else (if i < 748 then (if i < 746 then (if i < 745 then 18 else 10) else (if i < 747 then 10 else 6)) else (if i < 750 then (if i < 749 then 10 else 6) else (if i < 751 then 6 else 4)))) else (if i < 760 then (if i < 756 then (if i < 754 then (if i < 753 then 18 else 10) else (if i < 755 then 10 else 6)) else (if i < 758 then (if i < 757 then 10 else 6) else (if i < 759 then 6 else 4))) else (if i < 764 then (if i < 762 then (if i < 761 then 10 else 6) else (if i < 763 then 6 else 4)) else (if i < 766 then (if i < 765 then 6 else 4) else (if i < 767 then 4 else 3)))))))) else (if i < 896 then (if i < 832 then (if i < 800 then (if i < 784 then (if i < 776 then (if i < 772 then (if i < 770 then (if i < 769 then 84 else 72) else (if i < 771 then 71 else 38)) else (if i < 774 then (if i < 773 then 56 else 31) else (if i < 775 then 32 else 17))) else (if i < 780 then (if i < 778 then (if i < 777 then 56 else 31) else (if i < 779 then 32 else 17)) else (if i < 782 then (if i < 781 then 33 else 18) else (if i < 783 then 18 else 10)))) else (if i < 792 then (if i < 788 then (if i < 786 then (if i < 785 then 56 else 31) else (if i < 787 then 32 else 17)) else (if i < 790 then (if i < 789 then 33 else 18) else (if i < 791 then 18 else 10))) else (if i < 796 then (if i < 794 then (if i < 793 then 33 else 18) else (if i < 795 then 18 else 10)) else (if i < 798 then (if i < 797 then 18 else 10) else (if i < 799 then 10 else 6))))) else (if i < 816 then (if i < 808 then (if i < 804 then (if i < 802 then (if i < 801 then 56 else 31) else (if i < 803 then 32 else 17)) else (if i < 806 then (if i < 805 then 33 else 18) else (if i < 807 then 18 else 10))) else (if i < 812 then (if i < 810 then (if i < 809 then 33 else 18) else (if i < 811 then 18 else 10)) else (if i < 814 then (if i < 813 then 18 else 10) else (if i < 815 then 10 else 6)))) else (if i < 824 then (if i < 820 then (if i < 818 then (if i < 817 then 33 else 18) else (if i < 819 then 18 else 10)) else (if i < 822 then (if i < 821 then 18 else 10) else (if i < 823 then 10 else 6))) else (if i < 828 then (if i < 826 then (if i < 825 then 18 else 10) else (if i < 827 then 10 else 6)) else (if i < 830 then (if i < 829 then 10 else 6) else (if i < 831 then 6 else 4)))))) else (if i < 864 then (if i < 848 then (if i < 840 then (if i < 836 then (if i < 834 then (if i < 833 then 52 else 31) else (if i < 835 then 31 else 17)) else (if i < 838 then (if i < 837 then 32 else 18) else (if i < 839 then 18 else 10))) else (if i < 844 then (if i < 842 then (if i < 841 then 32 else 18) else (if i < 843 then 18 else 10)) else (if i < 846 then (if i < 845 then 18 else 10) else (if i < 847 then 10 else 6)))) else (if i < 856 then (if i < 852 then (if i < 850 then (if i < 849 then 32 else 18) else (if i < 851 then 18 else 10)) else (if i < 854 then (if i < 853 then 18 else 10) else (if i < 855 then 10 else 6))) else (if i < 860 then (if i < 858 then (if i < 857 then 18 else 10) else (if i < 859 then 10 else 6)) else (if i < 862 then (if i < 861 then 10 else 6) else (if i < 863 then 6 else 4))))) else (if i < 880 then (if i < 872 then (if i < 868 then (if i < 866 then (if i < 865 then 32 else 18) else (if i < 867 then 18 else 10)) else (if i < 870 then (if i < 869 then 18 else 10) else (if i < 871 then 10 else 6))) else (if i < 876 then (if i < 874 then (if i < 873 then 18 else 10) else (if i < 875 then 10 else 6)) else (if i < 878 then (if i < 877 then 10 else 6) else (if i < 879 then 6 else 4)))) else (if i < 888 then (if i < 884 then (if i < 882 then (if i < 881 then 18 else 10) else (if i < 883 then 10 else 6)) else (if i < 886 then (if i < 885 then 10 else 6) else (if i < 887 then 6 else 4))) else (if i < 892 then (if i < 890 then (if i < 889 then 10 else 6) else (if i < 891 then 6 else 4)) else (if i < 894 then (if i < 893 then 6 else 4) else (if i < 895 then 4 else 3))))))) else (if i < 960 then (if i < 928 then (if i < 912 then (if i < 904 then (if i < 900 then (if i < 898 then (if i < 897 then 49 else 38) else (if i < 899 then 31 else 17)) else (if i < 902 then (if i < 901 then 31 else 17) else (if i < 903 then 18 else 10))) else (if i < 908 then (if i < 906 then (if i < 905 then 31 else 17) else (if i < 907 then 18 else 10)) else (if i < 910 then (if i < 909 then 18 else 10) else (if i < 911 then 10 else 6)))) else (if i < 920 then (if i < 916 then (if i < 914 then (if i < 913 then 31 else 17) else (if i < 915 then 18 else 10)) else (if i < 918 then (if i < 917 then 18 else 10) else (if i < 919 then 10 else 6))) else (if i < 924 then (if i < 922 then (if i < 921 then 18 else 10) else (if i < 923 then 10 else 6)) else (if i < 926 then (if i < 925 then 10 else 6) else (if i < 927 then 6 else 4))))) else (if i < 944 then (if i < 936 then (if i < 932 then (if i < 930 then (if i < 929 then 31 else 17) else (if i < 931 then 18 else 10)) else (if i < 934 then (if i < 933 then 18 else 10) else (if i < 935 then 10 else 6))) else (if i < 940 then (if i < 938 then (if i < 937 then 18 else 10) else (if i < 939 then 10 else 6)) else (if i < 942 then (if i < 941 then 10 else 6) else (if i < 943 then 6 else 4)))) else (if i < 952 then (if i < 948 then (if i < 946 then (if i < 945 then 18 else 10) else (if i < 947 then 10 else 6)) else (if i < 950 then (if i < 949 then 10 else 6) else (if i < 951 then 6 else 4))) else (if i < 956 then (if i < 954 then (if i < 953 then 10 else 6) else (if i < 955 then 6 else 4)) else (if i < 958 then (if i < 957 then 6 else 4) else (if i < 959 then 4 else 3)))))) else (if i < 992 then (if i < 976 then (if i < 968 then (if i < 964 then (if i < 962 then (if i < 961 then 28 else 17) else (if i < 963 then 17 else 10)) else (if i < 966 then (if i < 965 then 17 else 10) else (if i < 967 then 10 else 6))) else (if i < 972 then (if i < 970 then (if i < 969 then 17 else 10) else (if i < 971 then 10 else 6)) else (if i < 974 then (if i < 973 then 10 else 6) else (if i < 975 then 6 else 4)))) else (if i < 984 then (if i < 980 then (if i < 978 then (if i < 977 then 17 else 10) else (if i < 979 then 10 else 6)) else (if i < 982 then (if i < 981 then 10 else 6) else (if i < 983 then 6 else 4))) else (if i < 988 then (if i < 986 then (if i < 985 then 10 else 6) else (if i < 987 then 6 else 4)) else (if i < 990 then (if i < 989 then 6 else 4) else (if i < 991 then 4 else 3))))) else (if i < 1008 then (if i < 1000 then (if i < 996 then (if i < 994 then (if i < 993 then 17 else 10) else (if i < 995 then 10 else 6)) else (if i < 998 then (if i < 997 then 10 else 6) else (if i < 999 then 6 else 4))) else (if i < 1004 then (if i < 1002 then (if i < 1001 then 10 else 6) else (if i < 1003 then 6 else 4)) else (if i < 1006 then (if i < 1005 then 6 else 4) else (if i < 1007 then 4 else 3)))) else (if i < 1016 then (if i < 1012 then (if i < 1010 then (if i < 1009 then 10 else 6) else (if i < 1011 then 6 else 4)) else (if i < 1014 then (if i < 1013 then 6 else 4) else (if i < 1015 then 4 else 3))) else (if i < 1020 then (if i < 1018 then (if i < 1017 then 6 else 4) else (if i < 1019 then 4 else 3)) else (if i < 1022 then (if i < 1021 then 4 else 3) else (if i < 1023 then 3 else 2)))))))))) else (if i < 1536 then (if i < 1280 then (if i < 1152 then (if i < 1088 then (if i < 1056 then (if i < 1040 then (if i < 1032 then (if i < 1028 then (if i < 1026 then (if i < 1025 then 111 else 107) else (if i < 1027 then 108 else 73)) else (if i < 1030 then (if i < 1029 then 105 else 74) else (if i < 1031 then 75 else 39))) else (if i < 1036 then (if i < 1034 then (if i < 1033 then 103 else 68) else (if i < 1035 then 76 else 40)) else (if i < 1038 then (if i < 1037 then 71 else 41) else (if i < 1039 then 41 else 20)))) else (if i < 1048 then (if i < 1044 then (if i < 1042 then (if i < 1041 then 94 else 54) else (if i < 1043 then 55 else 29)) else (if i < 1046 then (if i < 1045 then 56 else 30) else (if i < 1047 then 30 else 15))) else (if i < 1052 then (if i < 1050 then (if i < 1049 then 57 else 31) else (if i < 1051 then 31 else 16)) else (if i < 1054 then (if i < 1053 then 31 else 16) else (if i < 1055 then 16 else 8))))) else (if i < 1072 then (if i < 1064 then (if i < 1060 then (if i < 1058 then (if i < 1057 then 94 else 54) else (if i < 1059 then 55 else 29)) else (if i < 1062 then (if i < 1061 then 56 else 30) else (if i < 1063 then 30 else 15))) else (if i < 1068 then (if i < 1066 then (if i < 1065 then 57 else 31) else (if i < 1067 then 31 else 16)) else (if i < 1070 then (if i < 1069 then 31 else 16) else (if i < 1071 then 16 else 8)))) else (if i < 1080 then (if i < 1076 then (if i < 1074 then (if i < 1073 then 58 else 32) else (if i < 1075 then 32 else 17)) else (if i < 1078 then (if i < 1077 then 32 else 17) else (if i < 1079 then 17 else 9))) else (if i < 1084 then (if i < 1082 then (if i < 1081 then 32 else 17) else (if i < 1083 then 17 else 9)) else (if i < 1086 then (if i < 1085 then 17 else 9) else (if i < 1087 then 9 else 5)))))) else (if i < 1120 then (if i < 1104 then (if i < 1096 then (if i < 1092 then (if i < 1090 then (if i < 1089 then 90 else 55) else (if i < 1091 then 55 else 30)) else (if i < 1094 then (if i < 1093 then 64 else 31) else (if i < 1095 then 31 else 16))) else (if i < 1100 then (if i < 1098 then (if i < 1097 then 65 else 32) else (if i < 1099 then 32 else 17)) else (if i < 1102 then (if i < 1101 then 32 else 17) else (if i < 1103 then 17 else 9)))) else (if i < 1112 then (if i < 1108 then (if i < 1106 then (if i < 1105 then 58 else 33) else (if i < 1107 then 33 else 18)) else (if i < 1110 then (if i < 1109 then 33 else 18) else (if i < 1111 then 18 else 10))) else (if i < 1116 then (if i < 1114 then (if i < 1113 then 33 else 18) else (if i < 1115 then 18 else 10)) else (if i < 1118 then (if i < 1117 then 18 else 10) else (if i < 1119 then 10 else 6))))) else (if i < 1136 then (if i < 1128 then (if i < 1124 then (if i < 1122 then (if i < 1121 then 58 else 33) else (if i < 1123 then 33 else 18)) else (if i < 1126 then (if i < 1125 then 33 else 18) else (if i < 1127 then 18 else 10))) else (if i < 1132 then (if i < 1130 then (if i < 1129 then 33 else 18) else (if i < 1131 then 18 else 10)) else (if i < 1134 then (if i < 1133 then 18 else 10) else (if i < 1135 then 10 else 6)))) else (if i < 1144 then (if i < 1140 then (if i < 1138 then (if i < 1137 then 33 else 18) else (if i < 1139 then 18 else 10)) else (if i < 1142 then (if i < 1141 then 18 else 10) else (if i < 1143 then 10 else 6))) else (if i < 1148 then (if i < 1146 then (if i < 1145 then 18 else 10) else (if i < 1147 then 10 else 6)) else (if i < 1150 then (if i < 1149 then 10 else 6) else (if i < 1151 then 6 else 4))))))) else (if i < 1216 then (if i < 1184 then (if i < 1168 then (if i < 1160 then (if i < 1156 then (if i < 1154 then (if i < 1153 then 86 else 69) else (if i < 1155 then 55 else 30)) else (if i < 1158 then (if i < 1157 then 55 else 30) else (if i < 1159 then 31 else 16))) else (if i < 1164 then (if i < 1162 then (if i < 1161 then 64 else 37) else (if i < 1163 then 32 else 17)) else (if i < 1166 then (if i < 1165 then 32 else 17) else (if i < 1167 then 17 else 9)))) else (if i < 1176 then (if i < 1172 then (if i < 1170 then (if i < 1169 then 57 else 32) else (if i < 1171 then 33 else 18)) else (if i < 1174 then (if i < 1173 then 33 else 18) else (if i < 1175 then 18 else 10))) else (if i < 1180 then (if i < 1178 then (if i < 1177 then 33 else 18) else (if i < 1179 then 18 else 10)) else (if i < 1182 then (if i < 1181 then 18 else 10) else (if i < 1183 then 10 else 6))))) else (if i < 1200 then (if i < 1192 then (if i < 1188 then (if i < 1186 then (if i < 1185 then 57 else 32) else (if i < 1187 then 33 else 18)) else (if i < 1190 then (if i < 1189 then 33 else 18) else (if i < 1191 then 18 else 10))) else (if i < 1196 then (if i < 1194 then (if i < 1193 then 33 else 18) else (if i < 1195 then 18 else 10)) else (if i < 1198 then (if i < 1197 then 18 else 10) else (if i < 1199 then 10 else 6)))) else (if i < 1208 then (if i < 1204 then (if i < 1202 then (if i < 1201 then 33 else 18) else (if i < 1203 then 18 else 10)) else (if i < 1206 then (if i < 1205 then 18 else 10) else (if i < 1207 then 10 else 6))) else (if i < 1212 then (if i < 1210 then (if i < 1209 then 18 else 10) else (if i < 1211 then 10 else 6)) else (if i < 1214 then (if i < 1213 then 10 else 6) else (if i < 1215 then 6 else 4)))))) else (if i < 1248 then (if i < 1232 then (if i < 1224 then (if i < 1220 then (if i < 1218 then (if i < 1217 then 53 else 32) else (if i < 1219 then 32 else 18)) else (if i < 1222 then (if i < 1221 then 32 else 18) else (if i < 1223 then 18 else 10))) else (if i < 1228 then (if i < 1226 then (if i < 1225 then 32 else 18) else (if i < 1227 then 18 else 10)) else (if i < 1230 then (if i < 1229 then 18 else 10) else (if i < 1231 then 10 else 6)))) else (if i < 1240 then (if i < 1236 then (if i < 1234 then (if i < 1233 then 32 else 18) else (if i < 1235 then 18 else 10)) else (if i < 1238 then (if i < 1237 then 18 else 10) else (if i < 1239 then 10 else 6))) else (if i < 1244 then (if i < 1242 then (if i < 1241 then 18 else 10) else (if i < 1243 then 10 else 6)) else (if i < 1246 then (if i < 1245 then 10 else 6) else (if i < 1247 then 6 else 4))))) else (if i < 1264 then (if i < 1256 then (if i < 1252 then (if i < 1250 then (if i < 1249 then 32 else 18) else (if i < 1251 then 18 else 10)) else (if i < 1254 then (if i < 1253 then 18 else 10) else (if i < 1255 then 10 else 6))) else (if i < 1260 then (if i < 1258 then (if i < 1257 then 18 else 10) else (if i < 1259 then 10 else 6)) else (if i < 1262 then (if i < 1261 then 10 else 6) else (if i < 1263 then 6 else 4)))) else (if i < 1272 then (if i < 1268 then (if i < 1266 then (if i < 1265 then 18 else 10) else (if i < 1267 then 10 else 6)) else (if i < 1270 then (if i < 1269 then 10 else 6) else (if i < 1271 then 6 else 4))) else (if i < 1276 then (if i < 1274 then (if i < 1273 then 10 else 6) else (if i < 1275 then 6 else 4)) else (if i < 1278 then (if i < 1277 then 6 else 4) else (if i < 1279 then 4 else 3)))))))) else (if i < 1408 then (if i < 1344 then (if i < 1312 then (if i < 1296 then (if i < 1288 then (if i < 1284 then (if i < 1282 then (if i < 1281 then 83 else 75) else (if i < 1283 then 76 else 41)) else (if i < 1286 then (if i < 1285 then 55 else 30) else (if i < 1287 then 31 else 16))) else (if i < 1292 then (if i < 1290 then (if i < 1289 then 55 else 30) else (if i < 1291 then 31 else 16)) else (if i < 1294 then (if i < 1293 then 32 else 17) else (if i < 1295 then 17 else 9)))) else (if i < 1304 then (if i < 1300 then (if i < 1298 then (if i < 1297 then 56 else 31) else (if i < 1299 then 32 else 17)) else (if i < 1302 then (if i < 1301 then 33 else 18) else (if i < 1303 then 18 else 10))) else (if i < 1308 then (if i < 1306 then (if i < 1305 then 33 else 18) else (if i < 1307 then 18 else 10)) else (if i < 1310 then (if i < 1309 then 18 else 10) else (if i < 1311 then 10 else 6))))) else (if i < 1328 then (if i < 1320 then (if i < 1316 then (if i < 1314 then (if i < 1313 then 56 else 31) else (if i < 1315 then 32 else 17)) else (if i < 1318 then (if i < 1317 then 33 else 18) else (if i < 1319 then 18 else 10))) else (if i < 1324 then (if i < 1322 then (if i < 1321 then 33 else 18) else (if i < 1323 then 18 else 10)) else (if i < 1326 then (if i < 1325 then 18 else 10) else (if i < 1327 then 10 else 6)))) else (if i < 1336 then (if i < 1332 then (if i < 1330 then (if i < 1329 then 33 else 18) else (if i < 1331 then 18 else 10)) else (if i < 1334 then (if i < 1333 then 18 else 10) else (if i < 1335 then 10 else 6))) else (if i < 1340 then (if i < 1338 then (if i < 1337 then 18 else 10) else (if i < 1339 then 10 else 6)) else (if i < 1342 then (if i < 1341 then 10 else 6) else (if i < 1343 then 6 else 4)))))) else (if i < 1376 then (if i < 1360 then (if i < 1352 then (if i < 1348 then (if i < 1346 then (if i < 1345 then 52 else 31) else (if i < 1347 then 31 else 17)) else (if i < 1350 then (if i < 1349 then 32 else 18) else (if i < 1351 then 18 else 10))) else (if i < 1356 then (if i < 1354 then (if i < 1353 then 32 else 18) else (if i < 1355 then 18 else 10)) else (if i < 1358 then (if i < 1357 then 18 else 10) else (if i < 1359 then 10 else 6)))) else (if i < 1368 then (if i < 1364 then (if i < 1362 then (if i < 1361 then 32 else 18) else (if i < 1363 then 18 else 10)) else (if i < 1366 then (if i < 1365 then 18 else 10) else (if i < 1367 then 10 else 6))) else (if i < 1372 then (if i < 1370 then (if i < 1369 then 18 else 10) else (if i < 1371 then 10 else 6)) else (if i < 1374 then (if i < 1373 then 10 else 6) else (if i < 1375 then 6 else 4))))) else (if i < 1392 then (if i < 1384 then (if i < 1380 then (if i < 1378 then (if i < 1377 then 32 else 18) else (if i < 1379 then 18 else 10)) else (if i < 1382 then (if i < 1381 then 18 else 10) else (if i < 1383 then 10 else 6))) else (if i < 1388 then (if i < 1386 then (if i < 1385 then 18 else 10) else (if i < 1387 then 10 else 6)) else (if i < 1390 then (if i < 1389 then 10 else 6) else (if i < 1391 then 6 else 4)))) else (if i < 1400 then (if i < 1396 then (if i < 1394 then (if i < 1393 then 18 else 10) else (if i < 1395 then 10 else 6)) else (if i < 1398 then (if i < 1397 then 10 else 6) else (if i < 1399 then 6 else 4))) else (if i < 1404 then (if i < 1402 then (if i < 1401 then 10 else 6) else (if i < 1403 then 6 else 4)) else (if i < 1406 then (if i < 1405 then 6 else 4) else (if i < 1407 then 4 else 3))))))) else (if i < 1472 then (if i < 1440 then (if i < 1424 then (if i < 1416 then (if i < 1412 then (if i < 1410 then (if i < 1409 then 49 else 38) else (if i < 1411 then 31 else 17)) else (if i < 1414 then (if i < 1413 then 31 else 17) else (if i < 1415 then 18 else 10))) else (if i < 1420 then (if i < 1418 then (if i < 1417 then 31 else 17) else (if i < 1419 then 18 else 10)) else (if i < 1422 then (if i < 1421 then 18 else 10) else (if i < 1423 then 10 else 6)))) else (if i < 1432 then (if i < 1428 then (if i < 1426 then (if i < 1425 then 31 else 17) else (if i < 1427 then 18 else 10)) else (if i < 1430 then (if i < 1429 then 18 else 10) else (if i < 1431 then 10 else 6))) else (if i < 1436 then (if i < 1434 then (if i < 1433 then 18 else 10) else (if i < 1435 then 10 else 6)) else (if i < 1438 then (if i < 1437 then 10 else 6) else (if i < 1439 then 6 else 4))))) else (if i < 1456 then (if i < 1448 then (if i < 1444 then (if i < 1442 then (if i < 1441 then 31 else 17) else (if i < 1443 then 18 else 10)) else (if i < 1446 then (if i < 1445 then 18 else 10) else (if i < 1447 then 10 else 6))) else (if i < 1452 then (if i < 1450 then (if i < 1449 then 18 else 10) else (if i < 1451 then 10 else 6)) else (if i < 1454 then (if i < 1453 then 10 else 6) else (if i < 1455 then 6 else 4)))) else (if i < 1464 then (if i < 1460 then (if i < 1458 then (if i < 1457 then 18 else 10) else (if i < 1459 then 10 else 6)) else (if i < 1462 then (if i < 1461 then 10 else 6) else (if i < 1463 then 6 else 4))) else (if i < 1468 then (if i < 1466 then (if i < 1465 then 10 else 6) else (if i < 1467 then 6 else 4)) else (if i < 1470 then (if i < 1469 then 6 else 4) else (if i < 1471 then 4 else 3)))))) else (if i < 1504 then (if i < 1488 then (if i < 1480 then (if i < 1476 then (if i < 1474 then (if i < 1473 then 28 else 17) else (if i < 1475 then 17 else 10)) else (if i < 1478 then (if i < 1477 then 17 else 10) else (if i < 1479 then 10 else 6))) else (if i < 1484 then (if i < 1482 then (if i < 1481 then 17 else 10) else (if i < 1483 then 10 else 6)) else (if i < 1486 then (if i < 1485 then 10 else 6) else (if i < 1487 then 6 else 4)))) else (if i < 1496 then (if i < 1492 then (if i < 1490 then (if i < 1489 then 17 else 10) else (if i < 1491 then 10 else 6)) else (if i < 1494 then (if i < 1493 then 10 else 6) else (if i < 1495 then 6 else 4))) else (if i < 1500 then (if i < 1498 then (if i < 1497 then 10 else 6) else (if i < 1499 then 6 else 4)) else (if i < 1502 then (if i < 1501 then 6 else 4) else (if i < 1503 then 4 else 3))))) else (if i < 1520 then (if i < 1512 then (if i < 1508 then (if i < 1506 then (if i < 1505 then 17 else 10) else (if i < 1507 then 10 else 6)) else (if i < 1510 then (if i < 1509 then 10 else 6) else (if i < 1511 then 6 else 4))) else (if i < 1516 then (if i < 1514 then (if i < 1513 then 10 else 6) else (if i < 1515 then 6 else 4)) else (if i < 1518 then (if i < 1517 then 6 else 4) else (if i < 1519 then 4 else 3)))) else (if i < 1528 then (if i < 1524 then (if i < 1522 then (if i < 1521 then 10 else 6) else (if i < 1523 then 6 else 4)) else (if i < 1526 then (if i < 1525 then 6 else 4) else (if i < 1527 then 4 else 3))) else (if i < 1532 then (if i < 1530 then (if i < 1529 then 6 else 4) else (if i < 1531 then 4 else 3)) else (if i < 1534 then (if i < 1533 then 4 else 3) else (if i < 1535 then 3 else 2))))))))) else (if i < 1792 then (if i < 1664 then (if i < 1600 then (if i < 1568 then (if i < 1552 then (if i < 1544 then (if i < 1540 then (if i < 1538 then (if i < 1537 then 81 else 77) else (if i < 1539 then 75 else 42)) else (if i < 1542 then (if i < 1541 then 69 else 41) else (if i < 1543 then 38 else 21))) else (if i < 1548 then (if i < 1546 then (if i < 1545 then 55 else 30) else (if i < 1547 then 31 else 16)) else (if i < 1550 then (if i < 1549 then 32 else 17) else (if i < 1551 then 17 else 9)))) else (if i < 1560 then (if i < 1556 then (if i < 1554 then (if i < 1553 then 55 else 30) else (if i < 1555 then 31 else 16)) else (if i < 1558 then (if i < 1557 then 32 else 17) else (if i < 1559 then 17 else 9))) else (if i < 1564 then (if i < 1562 then (if i < 1561 then 33 else 18) else (if i < 1563 then 18 else 10)) else (if i < 1566 then (if i < 1565 then 18 else 10) else (if i < 1567 then 10 else 6))))) else (if i < 1584 then (if i < 1576 then (if i < 1572 then (if i < 1570 then (if i < 1569 then 55 else 30) else (if i < 1571 then 31 else 16)) else (if i < 1574 then (if i < 1573 then 32 else 17) else (if i < 1575 then 17 else 9))) else (if i < 1580 then (if i < 1578 then (if i < 1577 then 33 else 18) else (if i < 1579 then 18 else 10)) else (if i < 1582 then (if i < 1581 then 18 else 10) else (if i < 1583 then 10 else 6)))) else (if i < 1592 then (if i < 1588 then (if i < 1586 then (if i < 1585 then 33 else 18) else (if i < 1587 then 18 else 10)) else (if i < 1590 then (if i < 1589 then 18 else 10) else (if i < 1591 then 10 else 6))) else (if i < 1596 then (if i < 1594 then (if i < 1593 then 18 else 10) else (if i < 1595 then 10 else 6)) else (if i < 1598 then (if i < 1597 then 10 else 6) else (if i < 1599 then 6 else 4)))))) else (if i < 1632 then (if i < 1616 then (if i < 1608 then (if i < 1604 then (if i < 1602 then (if i < 1601 then 51 else 30) else (if i < 1603 then 30 else 16)) else (if i < 1606 then (if i < 1605 then 37 else 17) else (if i < 1607 then 17 else 9))) else (if i < 1612 then (if i < 1610 then (if i < 1609 then 32 else 18) else (if i < 1611 then 18 else 10)) else (if i < 1614 then (if i < 1613 then 18 else 10) else (if i < 1615 then 10 else 6)))) else (if i < 1624 then (if i < 1620 then (if i < 1618 then (if i < 1617 then 32 else 18) else (if i < 1619 then 18 else 10)) else (if i < 1622 then (if i < 1621 then 18 else 10) else (if i < 1623 then 10 else 6))) else (if i < 1628 then (if i < 1626 then (if i < 1625 then 18 else 10) else (if i < 1627 then 10 else 6)) else (if i < 1630 then (if i < 1629 then 10 else 6) else (if i < 1631 then 6 else 4))))) else (if i < 1648 then (if i < 1640 then (if i < 1636 then (if i < 1634 then (if i < 1633 then 32 else 18) else (if i < 1635 then 18 else 10)) else (if i < 1638 then (if i < 1637 then 18 else 10) else (if i < 1639 then 10 else 6))) else (if i < 1644 then (if i < 1642 then (if i < 1641 then 18 else 10) else (if i < 1643 then 10 else 6)) else (if i < 1646 then (if i < 1645 then 10 else 6) else (if i < 1647 then 6 else 4)))) else (if i < 1656 then (if i < 1652 then (if i < 1650 then (if i < 1649 then 18 else 10) else (if i < 1651 then 10 else 6)) else (if i < 1654 then (if i < 1653 then 10 else 6) else (if i < 1655 then 6 else 4))) else (if i < 1660 then (if i < 1658 then (if i < 1657 then 10 else 6) else (if i < 1659 then 6 else 4)) else (if i < 1662 then (if i < 1661 then 6 else 4) else (if i < 1663 then 4 else 3))))))) else (if i < 1728 then (if i < 1696 then (if i < 1680 then (if i < 1672 then (if i < 1668 then (if i < 1666 then (if i < 1665 then 48 else 41) else (if i < 1667 then 30 else 16)) else (if i < 1670 then (if i < 1669 then 30 else 16) else (if i < 1671 then 17 else 9))) else (if i < 1676 then (if i < 1674 then (if i < 1673 then 31 else 17) else (if i < 1675 then 18 else 10)) else (if i < 1678 then (if i < 1677 then 18 else 10) else (if i < 1679 then 10 else 6)))) else (if i < 1688 then (if i < 1684 then (if i < 1682 then (if i < 1681 then 31 else 17) else (if i < 1683 then 18 else 10)) else (if i < 1686 then (if i < 1685 then 18 else 10) else (if i < 1687 then 10 else 6))) else (if i < 1692 then (if i < 1690 then (if i < 1689 then 18 else 10) else (if i < 1691 then 10 else 6)) else (if i < 1694 then (if i < 1693 then 10 else 6) else (if i < 1695 then 6 else 4))))) else (if i < 1712 then (if i < 1704 then (if i < 1700 then (if i < 1698 then (if i < 1697 then 31 else 17) else (if i < 1699 then 18 else 10)) else (if i < 1702 then (if i < 1701 then 18 else 10) else (if i < 1703 then 10 else 6))) else (if i < 1708 then (if i < 1706 then (if i < 1705 then 18 else 10) else (if i < 1707 then 10 else 6)) else (if i < 1710 then (if i < 1709 then 10 else 6) else (if i < 1711 then 6 else 4)))) else (if i < 1720 then (if i < 1716 then (if i < 1714 then (if i < 1713 then 18 else 10) else (if i < 1715 then 10 else 6)) else (if i < 1718 then (if i < 1717 then 10 else 6) else (if i < 1719 then 6 else 4))) else (if i < 1724 then (if i < 1722 then (if i < 1721 then 10 else 6) else (if i < 1723 then 6 else 4)) else (if i < 1726 then (if i < 1725 then 6 else 4) else (if i < 1727 then 4 else 3)))))) else (if i < 1760 then (if i < 1744 then (if i < 1736 then (if i < 1732 then (if i < 1730 then (if i < 1729 then 28 else 17) else (if i < 1731 then 17 else 10)) else (if i < 1734 then (if i < 1733 then 17 else 10) else (if i < 1735 then 10 else 6))) else (if i < 1740 then (if i < 1738 then (if i < 1737 then 17 else 10) else (if i < 1739 then 10 else 6)) else (if i < 1742 then (if i < 1741 then 10 else 6) else (if i < 1743 then 6 else 4)))) else (if i < 1752 then (if i < 1748 then (if i < 1746 then (if i < 1745 then 17 else 10) else (if i < 1747 then 10 else 6)) else (if i < 1750 then (if i < 1749 then 10 else 6) else (if i < 1751 then 6 else 4))) else (if i < 1756 then (if i < 1754 then (if i < 1753 then 10 else 6) else (if i < 1755 then 6 else 4)) else (if i < 1758 then (if i < 1757 then 6 else 4) else (if i < 1759 then 4 else 3))))) else (if i < 1776 then (if i < 1768 then (if i < 1764 then (if i < 1762 then (if i < 1761 then 17 else 10) else (if i < 1763 then 10 else 6)) else (if i < 1766 then (if i < 1765 then 10 else 6) else (if i < 1767 then 6 else 4))) else (if i < 1772 then (if i < 1770 then (if i < 1769 then 10 else 6) else (if i < 1771 then 6 else 4)) else (if i < 1774 then (if i < 1773 then 6 else 4) else (if i < 1775 then 4 else 3)))) else (if i < 1784 then (if i < 1780 then (if i < 1778 then (if i < 1777 then 10 else 6) else (if i < 1779 then 6 else 4)) else (if i < 1782 then (if i < 1781 then 6 else 4) else (if i < 1783 then 4 else 3))) else (if i < 1788 then (if i < 1786 then (if i < 1785 then 6 else 4) else (if i < 1787 then 4 else 3)) else (if i < 1790 then (if i < 1789 then 4 else 3) else (if i < 1791 then 3 else 2)))))))) else (if i < 1920 then (if i < 1856 then (if i < 1824 then (if i < 1808 then (if i < 1800 then (if i < 1796 then (if i < 1794 then (if i < 1793 then 46 else 42) else (if i < 1795 then 41 else 21)) else (if i < 1798 then (if i < 1797 then 30 else 16) else (if i < 1799 then 17 else 9))) else (if i < 1804 then (if i < 1802 then (if i < 1801 then 30 else 16) else (if i < 1803 then 17 else 9)) else (if i < 1806 then (if i < 1805 then 18 else 10) else (if i < 1807 then 10 else 6)))) else (if i < 1816 then (if i < 1812 then (if i < 1810 then (if i < 1809 then 30 else 16) else (if i < 1811 then 17 else 9)) else (if i < 1814 then (if i < 1813 then 18 else 10) else (if i < 1815 then 10 else 6))) else (if i < 1820 then (if i < 1818 then (if i < 1817 then 18 else 10) else (if i < 1819 then 10 else 6)) else (if i < 1822 then (if i < 1821 then 10 else 6) else (if i < 1823 then 6 else 4))))) else (if i < 1840 then (if i < 1832 then (if i < 1828 then (if i < 1826 then (if i < 1825 then 30 else 16) else (if i < 1827 then 17 else 9)) else (if i < 1830 then (if i < 1829 then 18 else 10) else (if i < 1831 then 10 else 6))) else (if i < 1836 then (if i < 1834 then (if i < 1833 then 18 else 10) else (if i < 1835 then 10 else 6)) else (if i < 1838 then (if i < 1837 then 10 else 6) else (if i < 1839 then 6 else 4)))) else (if i < 1848 then (if i < 1844 then (if i < 1842 then (if i < 1841 then 18 else 10) else (if i < 1843 then 10 else 6)) else (if i < 1846 then (if i < 1845 then 10 else 6) else (if i < 1847 then 6 else 4))) else (if i < 1852 then (if i < 1850 then (if i < 1849 then 10 else 6) else (if i < 1851 then 6 else 4)) else (if i < 1854 then (if i < 1853 then 6 else 4) else (if i < 1855 then 4 else 3)))))) else (if i < 1888 then (if i < 1872 then (if i < 1864 then (if i < 1860 then (if i < 1858 then (if i < 1857 then 27 else 16) else (if i < 1859 then 16 else 9)) else (if i < 1862 then (if i < 1861 then 17 else 10) else (if i < 1863 then 10 else 6))) else (if i < 1868 then (if i < 1866 then (if i < 1865 then 17 else 10) else (if i < 1867 then 10 else 6)) else (if i < 1870 then (if i < 1869 then 10 else 6) else (if i < 1871 then 6 else 4)))) else (if i < 1880 then (if i < 1876 then (if i < 1874 then (if i < 1873 then 17 else 10) else (if i < 1875 then 10 else 6)) else (if i < 1878 then (if i < 1877 then 10 else 6) else (if i < 1879 then 6 else 4))) else (if i < 1884 then (if i < 1882 then (if i < 1881 then 10 else 6) else (if i < 1883 then 6 else 4)) else (if i < 1886 then (if i < 1885 then 6 else 4) else (if i < 1887 then 4 else 3))))) else (if i < 1904 then (if i < 1896 then (if i < 1892 then (if i < 1890 then (if i < 1889 then 17 else 10) else (if i < 1891 then 10 else 6)) else (if i < 1894 then (if i < 1893 then 10 else 6) else (if i < 1895 then 6 else 4))) else (if i < 1900 then (if i < 1898 then (if i < 1897 then 10 else 6) else (if i < 1899 then 6 else 4)) else (if i < 1902 then (if i < 1901 then 6 else 4) else (if i < 1903 then 4 else 3)))) else (if i < 1912 then (if i < 1908 then (if i < 1906 then (if i < 1905 then 10 else 6) else (if i < 1907 then 6 else 4)) else (if i < 1910 then (if i < 1909 then 6 else 4) else (if i < 1911 then 4 else 3))) else (if i < 1916 then (if i < 1914 then (if i < 1913 then 6 else 4) else (if i < 1915 then 4 else 3)) else (if i < 1918 then (if i < 1917 then 4 else 3) else (if i < 1919 then 3 else 2))))))) else (if i < 1984 then (if i < 1952 then (if i < 1936 then (if i < 1928 then (if i < 1924 then (if i < 1922 then (if i < 1921 then 25 else 21) else (if i < 1923 then 16 else 9)) else (if i < 1926 then (if i < 1925 then 16 else 9) else (if i < 1927 then 10 else 6))) else (if i < 1932 then (if i < 1930 then (if i < 1929 then 16 else 9) else (if i < 1931 then 10 else 6)) else (if i < 1934 then (if i < 1933 then 10 else 6) else (if i < 1935 then 6 else 4)))) else (if i < 1944 then (if i < 1940 then (if i < 1938 then (if i < 1937 then 16 else 9) else (if i < 1939 then 10 else 6)) else (if i < 1942 then (if i < 1941 then 10 else 6) else (if i < 1943 then 6 else 4))) else (if i < 1948 then (if i < 1946 then (if i < 1945 then 10 else 6) else (if i < 1947 then 6 else 4)) else (if i < 1950 then (if i < 1949 then 6 else 4) else (if i < 1951 then 4 else 3))))) else (if i < 1968 then (if i < 1960 then (if i < 1956 then (if i < 1954 then (if i < 1953 then 16 else 9) else (if i < 1955 then 10 else 6)) else (if i < 1958 then (if i < 1957 then 10 else 6) else (if i < 1959 then 6 else 4))) else (if i < 1964 then (if i < 1962 then (if i < 1961 then 10 else 6) else (if i < 1963 then 6 else 4)) else (if i < 1966 then (if i < 1965 then 6 else 4) else (if i < 1967 then 4 else 3)))) else (if i < 1976 then (if i < 1972 then (if i < 1970 then (if i < 1969 then 10 else 6) else (if i < 1971 then 6 else 4)) else (if i < 1974 then (if i < 1973 then 6 else 4) else (if i < 1975 then 4 else 3))) else (if i < 1980 then (if i < 1978 then (if i < 1977 then 6 else 4) else (if i < 1979 then 4 else 3)) else (if i < 1982 then (if i < 1981 then 4 else 3) else (if i < 1983 then 3 else 2)))))) else (if i < 2016 then (if i < 2000 then (if i < 1992 then (if i < 1988 then (if i < 1986 then (if i < 1985 then 14 else 9) else (if i < 1987 then 9 else 6)) else (if i < 1990 then (if i < 1989 then 9 else 6) else (if i < 1991 then 6 else 4))) else (if i < 1996 then (if i < 1994 then (if i < 1993 then 9 else 6) else (if i < 1995 then 6 else 4)) else (if i < 1998 then (if i < 1997 then 6 else 4) else (if i < 1999 then 4 else 3)))) else (if i < 2008 then (if i < 2004 then (if i < 2002 then (if i < 2001 then 9 else 6) else (if i < 2003 then 6 else 4)) else (if i < 2006 then (if i < 2005 then 6 else 4) else (if i < 2007 then 4 else 3))) else (if i < 2012 then (if i < 2010 then (if i < 2009 then 6 else 4) else (if i < 2011 then 4 else 3)) else (if i < 2014 then (if i < 2013 then 4 else 3) else (if i < 2015 then 3 else 2))))) else (if i < 2032 then (if i < 2024 then (if i < 2020 then (if i < 2018 then (if i < 2017 then 9 else 6) else (if i < 2019 then 6 else 4)) else (if i < 2022 then (if i < 2021 then 6 else 4) else (if i < 2023 then 4 else 3))) else (if i < 2028 then (if i < 2026 then (if i < 2025 then 6 else 4) else (if i < 2027 then 4 else 3)) else (if i < 2030 then (if i < 2029 then 4 else 3) else (if i < 2031 then 3 else 2)))) else (if i < 2040 then (if i < 2036 then (if i < 2034 then (if i < 2033 then 6 else 4) else (if i < 2035 then 4 else 3)) else (if i < 2038 then (if i < 2037 then 4 else 3) else (if i < 2039 then 3 else 2))) else (if i < 2044 then (if i < 2042 then (if i < 2041 then 4 else 3) else (if i < 2043 then 3 else 2)) else (if i < 2046 then (if i < 2045 then 3 else 2) else (if i < 2047 then 2 else 1))))))))))) else (if i < 3072 then (if i < 2560 then (if i < 2304 then (if i < 2176 then (if i < 2112 then (if i < 2080 then (if i < 2064 then (if i < 2056 then (if i < 2052 then (if i < 2050 then (if i < 2049 then 110 else 109) else (if i < 2051 then 107 else 78)) else (if i < 2054 then (if i < 2053 then 104 else 73) else (if i < 2055 then 77 else 43))) else (if i < 2060 then (if i < 2058 then (if i < 2057 then 102 else 67) else (if i < 2059 then 75 else 39)) else (if i < 2062 then (if i < 2061 then 72 else 42) else (if i < 2063 then 42 else 22)))) else (if i < 2072 then (if i < 2068 then (if i < 2066 then (if i < 2065 then 99 else 62) else (if i < 2067 then 69 else 36)) else (if i < 2070 then (if i < 2069 then 71 else 41) else (if i < 2071 then 41 else 20))) else (if i < 2076 then (if i < 2074 then (if i < 2073 then 66 else 38) else (if i < 2075 then 38 else 21)) else (if i < 2078 then (if i < 2077 then 38 else 21) else (if i < 2079 then 21 else 11))))) else (if i < 2096 then (if i < 2088 then (if i < 2084 then (if i < 2082 then (if i < 2081 then 94 else 54) else (if i < 2083 then 55 else 29)) else (if i < 2086 then (if i < 2085 then 56 else 30) else (if i < 2087 then 30 else 15))) else (if i < 2092 then (if i < 2090 then (if i < 2089 then 57 else 31) else (if i < 2091 then 31 else 16)) else (if i < 2094 then (if i < 2093 then 31 else 16) else (if i < 2095 then 16 else 8)))) else (if i < 2104 then (if i < 2100 then (if i < 2098 then (if i < 2097 then 58 else 32) else (if i < 2099 then 32 else 17)) else (if i < 2102 then (if i < 2101 then 32 else 17) else (if i < 2103 then 17 else 9))) else (if i < 2108 then (if i < 2106 then (if i < 2105 then 32 else 17) else (if i < 2107 then 17 else 9)) else (if i < 2110 then (if i < 2109 then 17 else 9) else (if i < 2111 then 9 else 5)))))) else (if i < 2144 then (if i < 2128 then (if i < 2120 then (if i < 2116 then (if i < 2114 then (if i < 2113 then 89 else 54) else (if i < 2115 then 54 else 29)) else (if i < 2118 then (if i < 2117 then 59 else 30) else (if i < 2119 then 30 else 15))) else (if i < 2124 then (if i < 2122 then (if i < 2121 then 60 else 31) else (if i < 2123 then 31 else 16)) else (if i < 2126 then (if i < 2125 then 31 else 16) else (if i < 2127 then 16 else 8)))) else (if i < 2136 then (if i < 2132 then (if i < 2130 then (if i < 2129 then 61 else 32) else (if i < 2131 then 32 else 17)) else (if i < 2134 then (if i < 2133 then 32 else 17) else (if i < 2135 then 17 else 9))) else (if i < 2140 then (if i < 2138 then (if i < 2137 then 32 else 17) else (if i < 2139 then 17 else 9)) else (if i < 2142 then (if i < 2141 then 17 else 9) else (if i < 2143 then 9 else 5))))) else (if i < 2160 then (if i < 2152 then (if i < 2148 then (if i < 2146 then (if i < 2145 then 58 else 33) else (if i < 2147 then 33 else 18)) else (if i < 2150 then (if i < 2149 then 33 else 18) else (if i < 2151 then 18 else 10))) else (if i < 2156 then (if i < 2154 then (if i < 2153 then 33 else 18) else (if i < 2155 then 18 else 10)) else (if i < 2158 then (if i < 2157 then 18 else 10) else (if i < 2159 then 10 else 6)))) else (if i < 2168 then (if i < 2164 then (if i < 2162 then (if i < 2161 then 33 else 18) else (if i < 2163 then 18 else 10)) else (if i < 2166 then (if i < 2165 then 18 else 10) else (if i < 2167 then 10 else 6))) else (if i < 2172 then (if i < 2170 then (if i < 2169 then 18 else 10) else (if i < 2171 then 10 else 6)) else (if i < 2174 then (if i < 2173 then 10 else 6) else (if i < 2175 then 6 else 4))))))) else (if i < 2240 then (if i < 2208 then (if i < 2192 then (if i < 2184 then (if i < 2180 then (if i < 2178 then (if i < 2177 then 85 else 62) else (if i < 2179 then 54 else 29)) else (if i < 2182 then (if i < 2181 then 54 else 29) else (if i < 2183 then 30 else 15))) else (if i < 2188 then (if i < 2186 then (if i < 2185 then 63 else 34) else (if i < 2187 then 31 else 16)) else (if i < 2190 then (if i < 2189 then 31 else 16) else (if i < 2191 then 16 else 8)))) else (if i < 2200 then (if i < 2196 then (if i < 2194 then (if i < 2193 then 60 else 35) else (if i < 2195 then 32 else 17)) else (if i < 2198 then (if i < 2197 then 32 else 17) else (if i < 2199 then 17 else 9))) else (if i < 2204 then (if i < 2202 then (if i < 2201 then 32 else 17) else (if i < 2203 then 17 else 9)) else (if i < 2206 then (if i < 2205 then 17 else 9) else (if i < 2207 then 9 else 5))))) else (if i < 2224 then (if i < 2216 then (if i < 2212 then (if i < 2210 then (if i < 2209 then 57 else 32) else (if i < 2211 then 33 else 18)) else (if i < 2214 then (if i < 2213 then 33 else 18) else (if i < 2215 then 18 else 10))) else (if i < 2220 then (if i < 2218 then (if i < 2217 then 33 else 18) else (if i < 2219 then 18 else 10)) else (if i < 2222 then (if i < 2221 then 18 else 10) else (if i < 2223 then 10 else 6)))) else (if i < 2232 then (if i < 2228 then (if i < 2226 then (if i < 2225 then 33 else 18) else (if i < 2227 then 18 else 10)) else (if i < 2230 then (if i < 2229 then 18 else 10) else (if i < 2231 then 10 else 6))) else (if i < 2236 then (if i < 2234 then (if i < 2233 then 18 else 10) else (if i < 2235 then 10 else 6)) else (if i < 2238 then (if i < 2237 then 10 else 6) else (if i < 2239 then 6 else 4)))))) else (if i < 2272 then (if i < 2256 then (if i < 2248 then (if i < 2244 then (if i < 2242 then (if i < 2241 then 53 else 32) else (if i < 2243 then 32 else 18)) else (if i < 2246 then (if i < 2245 then 32 else 18) else (if i < 2247 then 18 else 10))) else (if i < 2252 then (if i < 2250 then (if i < 2249 then 32 else 18) else (if i < 2251 then 18 else 10)) else (if i < 2254 then (if i < 2253 then 18 else 10) else (if i < 2255 then 10 else 6)))) else (if i < 2264 then (if i < 2260 then (if i < 2258 then (if i < 2257 then 32 else 18) else (if i < 2259 then 18 else 10)) else (if i < 2262 then (if i < 2261 then 18 else 10) else (if i < 2263 then 10 else 6))) else (if i < 2268 then (if i < 2266 then (if i < 2265 then 18 else 10) else (if i < 2267 then 10 else 6)) else (if i < 2270 then (if i < 2269 then 10 else 6) else (if i < 2271 then 6 else 4))))) else (if i < 2288 then (if i < 2280 then (if i < 2276 then (if i < 2274 then (if i < 2273 then 32 else 18) else (if i < 2275 then 18 else 10)) else (if i < 2278 then (if i < 2277 then 18 else 10) else (if i < 2279 then 10 else 6))) else (if i < 2284 then (if i < 2282 then (if i < 2281 then 18 else 10) else (if i < 2283 then 10 else 6)) else (if i < 2286 then (if i < 2285 then 10 else 6) else (if i < 2287 then 6 else 4)))) else (if i < 2296 then (if i < 2292 then (if i < 2290 then (if i < 2289 then 18 else 10) else (if i < 2291 then 10 else 6)) else (if i < 2294 then (if i < 2293 then 10 else 6) else (if i < 2295 then 6 else 4))) else (if i < 2300 then (if i < 2298 then (if i < 2297 then 10 else 6) else (if i < 2299 then 6 else 4)) else (if i < 2302 then (if i < 2301 then 6 else 4) else (if i < 2303 then 4 else 3)))))))) else (if i < 2432 then (if i < 2368 then (if i < 2336 then (if i < 2320 then (if i < 2312 then (if i < 2308 then (if i < 2306 then (if i < 2305 then 82 else 67) else (if i < 2307 then 68 else 36)) else (if i < 2310 then (if i < 2309 then 54 else 29) else (if i < 2311 then 30 else 15))) else (if i < 2316 then (if i < 2314 then (if i < 2313 then 54 else 29) else (if i < 2315 then 30 else 15)) else (if i < 2318 then (if i < 2317 then 31 else 16) else (if i < 2319 then 16 else 8)))) else (if i < 2328 then (if i < 2324 then (if i < 2322 then (if i < 2321 then 59 else 34) else (if i < 2323 then 37 else 19)) else (if i < 2326 then (if i < 2325 then 32 else 17) else (if i < 2327 then 17 else 9))) else (if i < 2332 then (if i < 2330 then (if i < 2329 then 32 else 17) else (if i < 2331 then 17 else 9)) else (if i < 2334 then (if i < 2333 then 17 else 9) else (if i < 2335 then 9 else 5))))) else (if i < 2352 then (if i < 2344 then (if i < 2340 then (if i < 2338 then (if i < 2337 then 56 else 31) else (if i < 2339 then 32 else 17)) else (if i < 2342 then (if i < 2341 then 33 else 18) else (if i < 2343 then 18 else 10))) else (if i < 2348 then (if i < 2346 then (if i < 2345 then 33 else 18) else (if i < 2347 then 18 else 10)) else (if i < 2350 then (if i < 2349 then 18 else 10) else (if i < 2351 then 10 else 6)))) else (if i < 2360 then (if i < 2356 then (if i < 2354 then (if i < 2353 then 33 else 18) else (if i < 2355 then 18 else 10)) else (if i < 2358 then (if i < 2357 then 18 else 10) else (if i < 2359 then 10 else 6))) else (if i < 2364 then (if i < 2362 then (if i < 2361 then 18 else 10) else (if i < 2363 then 10 else 6)) else (if i < 2366 then (if i < 2365 then 10 else 6) else (if i < 2367 then 6 else 4)))))) else (if i < 2400 then (if i < 2384 then (if i < 2376 then (if i < 2372 then (if i < 2370 then (if i < 2369 then 52 else 31) else (if i < 2371 then 31 else 17)) else (if i < 2374 then (if i < 2373 then 32 else 18) else (if i < 2375 then 18 else 10))) else (if i < 2380 then (if i < 2378 then (if i < 2377 then 32 else 18) else (if i < 2379 then 18 else 10)) else (if i < 2382 then (if i < 2381 then 18 else 10) else (if i < 2383 then 10 else 6)))) else (if i < 2392 then (if i < 2388 then (if i < 2386 then (if i < 2385 then 32 else 18) else (if i < 2387 then 18 else 10)) else (if i < 2390 then (if i < 2389 then 18 else 10) else (if i < 2391 then 10 else 6))) else (if i < 2396 then (if i < 2394 then (if i < 2393 then 18 else 10) else (if i < 2395 then 10 else 6)) else (if i < 2398 then (if i < 2397 then 10 else 6) else (if i < 2399 then 6 else 4))))) else (if i < 2416 then (if i < 2408 then (if i < 2404 then (if i < 2402 then (if i < 2401 then 32 else 18) else (if i < 2403 then 18 else 10)) else (if i < 2406 then (if i < 2405 then 18 else 10) else (if i < 2407 then 10 else 6))) else (if i < 2412 then (if i < 2410 then (if i < 2409 then 18 else 10) else (if i < 2411 then 10 else 6)) else (if i < 2414 then (if i < 2413 then 10 else 6) else (if i < 2415 then 6 else 4)))) else (if i < 2424 then (if i < 2420 then (if i < 2418 then (if i < 2417 then 18 else 10) else (if i < 2419 then 10 else 6)) else (if i < 2422 then (if i < 2421 then 10 else 6) else (if i < 2423 then 6 else 4))) else (if i < 2428 then (if i < 2426 then (if i < 2425 then 10 else 6) else (if i < 2427 then 6 else 4)) else (if i < 2430 then (if i < 2429 then 6 else 4) else (if i < 2431 then 4 else 3))))))) else (if i < 2496 then (if i < 2464 then (if i < 2448 then (if i < 2440 then (if i < 2436 then (if i < 2434 then (if i < 2433 then 49 else 38) else (if i < 2435 then 31 else 17)) else (if i < 2438 then (if i < 2437 then 31 else 17) else (if i < 2439 then 18 else 10))) else (if i < 2444 then (if i < 2442 then (if i < 2441 then 31 else 17) else (if i < 2443 then 18 else 10)) else (if i < 2446 then (if i < 2445 then 18 else 10) else (if i < 2447 then 10 else 6)))) else (if i < 2456 then (if i < 2452 then (if i < 2450 then (if i < 2449 then 31 else 17) else (if i < 2451 then 18 else 10)) else (if i < 2454 then (if i < 2453 then 18 else 10) else (if i < 2455 then 10 else 6))) else (if i < 2460 then (if i < 2458 then (if i < 2457 then 18 else 10) else (if i < 2459 then 10 else 6)) else (if i < 2462 then (if i < 2461 then 10 else 6) else (if i < 2463 then 6 else 4))))) else (if i < 2480 then (if i < 2472 then (if i < 2468 then (if i < 2466 then (if i < 2465 then 31 else 17) else (if i < 2467 then 18 else 10)) else (if i < 2470 then (if i < 2469 then 18 else 10) else (if i < 2471 then 10 else 6))) else (if i < 2476 then (if i < 2474 then (if i < 2473 then 18 else 10) else (if i < 2475 then 10 else 6)) else (if i < 2478 then (if i < 2477 then 10 else 6) else (if i < 2479 then 6 else 4)))) else (if i < 2488 then (if i < 2484 then (if i < 2482 then (if i < 2481 then 18 else 10) else (if i < 2483 then 10 else 6)) else (if i < 2486 then (if i < 2485 then 10 else 6) else (if i < 2487 then 6 else 4))) else (if i < 2492 then (if i < 2490 then (if i < 2489 then 10 else 6) else (if i < 2491 then 6 else 4)) else (if i < 2494 then (if i < 2493 then 6 else 4) else (if i < 2495 then 4 else 3)))))) else (if i < 2528 then (if i < 2512 then (if i < 2504 then (if i < 2500 then (if i < 2498 then (if i < 2497 then 28 else 17) else (if i < 2499 then 17 else 10)) else (if i < 2502 then (if i < 2501 then 17 else 10) else (if i < 2503 then 10 else 6))) else (if i < 2508 then (if i < 2506 then (if i < 2505 then 17 else 10) else (if i < 2507 then 10 else 6)) else (if i < 2510 then (if i < 2509 then 10 else 6) else (if i < 2511 then 6 else 4)))) else (if i < 2520 then (if i < 2516 then (if i < 2514 then (if i < 2513 then 17 else 10) else (if i < 2515 then 10 else 6)) else (if i < 2518 then (if i < 2517 then 10 else 6) else (if i < 2519 then 6 else 4))) else (if i < 2524 then (if i < 2522 then (if i < 2521 then 10 else 6) else (if i < 2523 then 6 else 4)) else (if i < 2526 then (if i < 2525 then 6 else 4) else (if i < 2527 then 4 else 3))))) else (if i < 2544 then (if i < 2536 then (if i < 2532 then (if i < 2530 then (if i < 2529 then 17 else 10) else (if i < 2531 then 10 else 6)) else (if i < 2534 then (if i < 2533 then 10 else 6) else (if i < 2535 then 6 else 4))) else (if i < 2540 then (if i < 2538 then (if i < 2537 then 10 else 6) else (if i < 2539 then 6 else 4)) else (if i < 2542 then (if i < 2541 then 6 else 4) else (if i < 2543 then 4 else 3)))) else (if i < 2552 then (if i < 2548 then (if i < 2546 then (if i < 2545 then 10 else 6) else (if i < 2547 then 6 else 4)) else (if i < 2550 then (if i < 2549 then 6 else 4) else (if i < 2551 then 4 else 3))) else (if i < 2556 then (if i < 2554 then (if i < 2553 then 6 else 4) else (if i < 2555 then 4 else 3)) else (if i < 2558 then (if i < 2557 then 4 else 3) else (if i < 2559 then 3 else 2))))))))) else (if i < 2816 then (if i < 2688 then (if i < 2624 then (if i < 2592 then (if i < 2576 then (if i < 2568 then (if i < 2564 then (if i < 2562 then (if i < 2561 then 80 else 73) else (if i < 2563 then 74 else 39)) else (if i < 2566 then (if i < 2565 then 68 else 40) else (if i < 2567 then 41 else 20))) else (if i < 2572 then (if i < 2570 then (if i < 2569 then 54 else 29) else (if i < 2571 then 30 else 15)) else (if i < 2574 then (if i < 2573 then 31 else 16) else (if i < 2575 then 16 else 8)))) else (if i < 2584 then (if i < 2580 then (if i < 2578 then (if i < 2577 then 54 else 29) else (if i < 2579 then 30 else 15)) else (if i < 2582 then (if i < 2581 then 31 else 16) else (if i < 2583 then 16 else 8))) else (if i < 2588 then (if i < 2586 then (if i < 2585 then 32 else 17) else (if i < 2587 then 17 else 9)) else (if i < 2590 then (if i < 2589 then 17 else 9) else (if i < 2591 then 9 else 5))))) else (if i < 2608 then (if i < 2600 then (if i < 2596 then (if i < 2594 then (if i < 2593 then 55 else 30) else (if i < 2595 then 31 else 16)) else (if i < 2598 then (if i < 2597 then 32 else 17) else (if i < 2599 then 17 else 9))) else (if i < 2604 then (if i < 2602 then (if i < 2601 then 33 else 18) else (if i < 2603 then 18 else 10)) else (if i < 2606 then (if i < 2605 then 18 else 10) else (if i < 2607 then 10 else 6)))) else (if i < 2616 then (if i < 2612 then (if i < 2610 then (if i < 2609 then 33 else 18) else (if i < 2611 then 18 else 10)) else (if i < 2614 then (if i < 2613 then 18 else 10) else (if i < 2615 then 10 else 6))) else (if i < 2620 then (if i < 2618 then (if i < 2617 then 18 else 10) else (if i < 2619 then 10 else 6)) else (if i < 2622 then (if i < 2621 then 10 else 6) else (if i < 2623 then 6 else 4)))))) else (if i < 2656 then (if i < 2640 then (if i < 2632 then (if i < 2628 then (if i < 2626 then (if i < 2625 then 51 else 30) else (if i < 2627 then 30 else 16)) else (if i < 2630 then (if i < 2629 then 37 else 17) else (if i < 2631 then 17 else 9))) else (if i < 2636 then (if i < 2634 then (if i < 2633 then 32 else 18) else (if i < 2635 then 18 else 10)) else (if i < 2638 then (if i < 2637 then 18 else 10) else (if i < 2639 then 10 else 6)))) else (if i < 2648 then (if i < 2644 then (if i < 2642 then (if i < 2641 then 32 else 18) else (if i < 2643 then 18 else 10)) else (if i < 2646 then (if i < 2645 then 18 else 10) else (if i < 2647 then 10 else 6))) else (if i < 2652 then (if i < 2650 then (if i < 2649 then 18 else 10) else (if i < 2651 then 10 else 6)) else (if i < 2654 then (if i < 2653 then 10 else 6) else (if i < 2655 then 6 else 4))))) else (if i < 2672 then (if i < 2664 then (if i < 2660 then (if i < 2658 then (if i < 2657 then 32 else 18) else (if i < 2659 then 18 else 10)) else (if i < 2662 then (if i < 2661 then 18 else 10) else (if i < 2663 then 10 else 6))) else (if i < 2668 then (if i < 2666 then (if i < 2665 then 18 else 10) else (if i < 2667 then 10 else 6)) else (if i < 2670 then (if i < 2669 then 10 else 6) else (if i < 2671 then 6 else 4)))) else (if i < 2680 then (if i < 2676 then (if i < 2674 then (if i < 2673 then 18 else 10) else (if i < 2675 then 10 else 6)) else (if i < 2678 then (if i < 2677 then 10 else 6) else (if i < 2679 then 6 else 4))) else (if i < 2684 then (if i < 2682 then (if i < 2681 then 10 else 6) else (if i < 2683 then 6 else 4)) else (if i < 2686 then (if i < 2685 then 6 else 4) else (if i < 2687 then 4 else 3))))))) else (if i < 2752 then (if i < 2720 then (if i < 2704 then (if i < 2696 then (if i < 2692 then (if i < 2690 then (if i < 2689 then 48 else 41) else (if i < 2691 then 30 else 16)) else (if i < 2694 then (if i < 2693 then 30 else 16) else (if i < 2695 then 17 else 9))) else (if i < 2700 then (if i < 2698 then (if i < 2697 then 31 else 17) else (if i < 2699 then 18 else 10)) else (if i < 2702 then (if i < 2701 then 18 else 10) else (if i < 2703 then 10 else 6)))) else (if i < 2712 then (if i < 2708 then (if i < 2706 then (if i < 2705 then 31 else 17) else (if i < 2707 then 18 else 10)) else (if i < 2710 then (if i < 2709 then 18 else 10) else (if i < 2711 then 10 else 6))) else (if i < 2716 then (if i < 2714 then (if i < 2713 then 18 else 10) else (if i < 2715 then 10 else 6)) else (if i < 2718 then (if i < 2717 then 10 else 6) else (if i < 2719 then 6 else 4))))) else (if i < 2736 then (if i < 2728 then (if i < 2724 then (if i < 2722 then (if i < 2721 then 31 else 17) else (if i < 2723 then 18 else 10)) else (if i < 2726 then (if i < 2725 then 18 else 10) else (if i < 2727 then 10 else 6))) else (if i < 2732 then (if i < 2730 then (if i < 2729 then 18 else 10) else (if i < 2731 then 10 else 6)) else (if i < 2734 then (if i < 2733 then 10 else 6) else (if i < 2735 then 6 else 4)))) else (if i < 2744 then (if i < 2740 then (if i < 2738 then (if i < 2737 then 18 else 10) else (if i < 2739 then 10 else 6)) else (if i < 2742 then (if i < 2741 then 10 else 6) else (if i < 2743 then 6 else 4))) else (if i < 2748 then (if i < 2746 then (if i < 2745 then 10 else 6) else (if i < 2747 then 6 else 4)) else (if i < 2750 then (if i < 2749 then 6 else 4) else (if i < 2751 then 4 else 3)))))) else (if i < 2784 then (if i < 2768 then (if i < 2760 then (if i < 2756 then (if i < 2754 then (if i < 2753 then 28 else 17) else (if i < 2755 then 17 else 10)) else (if i < 2758 then (if i < 2757 then 17 else 10) else (if i < 2759 then 10 else 6))) else (if i < 2764 then (if i < 2762 then (if i < 2761 then 17 else 10) else (if i < 2763 then 10 else 6)) else (if i < 2766 then (if i < 2765 then 10 else 6) else (if i < 2767 then 6 else 4)))) else (if i < 2776 then (if i < 2772 then (if i < 2770 then (if i < 2769 then 17 else 10) else (if i < 2771 then 10 else 6)) else (if i < 2774 then (if i < 2773 then 10 else 6) else (if i < 2775 then 6 else 4))) else (if i < 2780 then (if i < 2778 then (if i < 2777 then 10 else 6) else (if i < 2779 then 6 else 4)) else (if i < 2782 then (if i < 2781 then 6 else 4) else (if i < 2783 then 4 else 3))))) else (if i < 2800 then (if i < 2792 then (if i < 2788 then (if i < 2786 then (if i < 2785 then 17 else 10) else (if i < 2787 then 10 else 6)) else (if i < 2790 then (if i < 2789 then 10 else 6) else (if i < 2791 then 6 else 4))) else (if i < 2796 then (if i < 2794 then (if i < 2793 then 10 else 6) else (if i < 2795 then 6 else 4)) else (if i < 2798 then (if i < 2797 then 6 else 4) else (if i < 2799 then 4 else 3)))) else (if i < 2808 then (if i < 2804 then (if i < 2802 then (if i < 2801 then 10 else 6) else (if i < 2803 then 6 else 4)) else (if i < 2806 then (if i < 2805 then 6 else 4) else (if i < 2807 then 4 else 3))) else (if i < 2812 then (if i < 2810 then (if i < 2809 then 6 else 4) else (if i < 2811 then 4 else 3)) else (if i < 2814 then (if i < 2813 then 4 else 3) else (if i < 2815 then 3 else 2)))))))) else (if i < 2944 then (if i < 2880 then (if i < 2848 then (if i < 2832 then (if i < 2824 then (if i < 2820 then (if i < 2818 then (if i < 2817 then 46 else 42) else (if i < 2819 then 41 else 21)) else (if i < 2822 then (if i < 2821 then 30 else 16) else (if i < 2823 then 17 else 9))) else (if i < 2828 then (if i < 2826 then (if i < 2825 then 30 else 16) else (if i < 2827 then 17 else 9)) else (if i < 2830 then (if i < 2829 then 18 else 10) else (if i < 2831 then 10 else 6)))) else (if i < 2840 then (if i < 2836 then (if i < 2834 then (if i < 2833 then 30 else 16) else (if i < 2835 then 17 else 9)) else (if i < 2838 then (if i < 2837 then 18 else 10) else (if i < 2839 then 10 else 6))) else (if i < 2844 then (if i < 2842 then (if i < 2841 then 18 else 10) else (if i < 2843 then 10 else 6)) else (if i < 2846 then (if i < 2845 then 10 else 6) else (if i < 2847 then 6 else 4))))) else (if i < 2864 then (if i < 2856 then (if i < 2852 then (if i < 2850 then (if i < 2849 then 30 else 16) else (if i < 2851 then 17 else 9)) else (if i < 2854 then (if i < 2853 then 18 else 10) else (if i < 2855 then 10 else 6))) else (if i < 2860 then (if i < 2858 then (if i < 2857 then 18 else 10) else (if i < 2859 then 10 else 6)) else (if i < 2862 then (if i < 2861 then 10 else 6) else (if i < 2863 then 6 else 4)))) else (if i < 2872 then (if i < 2868 then (if i < 2866 then (if i < 2865 then 18 else 10) else (if i < 2867 then 10 else 6)) else (if i < 2870 then (if i < 2869 then 10 else 6) else (if i < 2871 then 6 else 4))) else (if i < 2876 then (if i < 2874 then (if i < 2873 then 10 else 6) else (if i < 2875 then 6 else 4)) else (if i < 2878 then (if i < 2877 then 6 else 4) else (if i < 2879 then 4 else 3)))))) else (if i < 2912 then (if i < 2896 then (if i < 2888 then (if i < 2884 then (if i < 2882 then (if i < 2881 then 27 else 16) else (if i < 2883 then 16 else 9)) else (if i < 2886 then (if i < 2885 then 17 else 10) else (if i < 2887 then 10 else 6))) else (if i < 2892 then (if i < 2890 then (if i < 2889 then 17 else 10) else (if i < 2891 then 10 else 6)) else (if i < 2894 then (if i < 2893 then 10 else 6) else (if i < 2895 then 6 else 4)))) else (if i < 2904 then (if i < 2900 then (if i < 2898 then (if i < 2897 then 17 else 10) else (if i < 2899 then 10 else 6)) else (if i < 2902 then (if i < 2901 then 10 else 6) else (if i < 2903 then 6 else 4))) else (if i < 2908 then (if i < 2906 then (if i < 2905 then 10 else 6) else (if i < 2907 then 6 else 4)) else (if i < 2910 then (if i < 2909 then 6 else 4) else (if i < 2911 then 4 else 3))))) else (if i < 2928 then (if i < 2920 then (if i < 2916 then (if i < 2914 then (if i < 2913 then 17 else 10) else (if i < 2915 then 10 else 6)) else (if i < 2918 then (if i < 2917 then 10 else 6) else (if i < 2919 then 6 else 4))) else (if i < 2924 then (if i < 2922 then (if i < 2921 then 10 else 6) else (if i < 2923 then 6 else 4)) else (if i < 2926 then (if i < 2925 then 6 else 4) else (if i < 2927 then 4 else 3)))) else (if i < 2936 then (if i < 2932 then (if i < 2930 then (if i < 2929 then 10 else 6) else (if i < 2931 then 6 else 4)) else (if i < 2934 then (if i < 2933 then 6 else 4) else (if i < 2935 then 4 else 3))) else (if i < 2940 then (if i < 2938 then (if i < 2937 then 6 else 4) else (if i < 2939 then 4 else 3)) else (if i < 2942 then (if i < 2941 then 4 else 3) else (if i < 2943 then 3 else 2))))))) else (if i < 3008 then (if i < 2976 then (if i < 2960 then (if i < 2952 then (if i < 2948 then (if i < 2946 then (if i < 2945 then 25 else 21) else (if i < 2947 then 16 else 9)) else (if i < 2950 then (if i < 2949 then 16 else 9) else (if i < 2951 then 10 else 6))) else (if i < 2956 then (if i < 2954 then (if i < 2953 then 16 else 9) else (if i < 2955 then 10 else 6)) else (if i < 2958 then (if i < 2957 then 10 else 6) else (if i < 2959 then 6 else 4)))) else (if i < 2968 then (if i < 2964 then (if i < 2962 then (if i < 2961 then 16 else 9) else (if i < 2963 then 10 else 6)) else (if i < 2966 then (if i < 2965 then 10 else 6) else (if i < 2967 then 6 else 4))) else (if i < 2972 then (if i < 2970 then (if i < 2969 then 10 else 6) else (if i < 2971 then 6 else 4)) else (if i < 2974 then (if i < 2973 then 6 else 4) else (if i < 2975 then 4 else 3))))) else (if i < 2992 then (if i < 2984 then (if i < 2980 then (if i < 2978 then (if i < 2977 then 16 else 9) else (if i < 2979 then 10 else 6)) else (if i < 2982 then (if i < 2981 then 10 else 6) else (if i < 2983 then 6 else 4))) else (if i < 2988 then (if i < 2986 then (if i < 2985 then 10 else 6) else (if i < 2987 then 6 else 4)) else (if i < 2990 then (if i < 2989 then 6 else 4) else (if i < 2991 then 4 else 3)))) else (if i < 3000 then (if i < 2996 then (if i < 2994 then (if i < 2993 then 10 else 6) else (if i < 2995 then 6 else 4)) else (if i < 2998 then (if i < 2997 then 6 else 4) else (if i < 2999 then 4 else 3))) else (if i < 3004 then (if i < 3002 then (if i < 3001 then 6 else 4) else (if i < 3003 then 4 else 3)) else (if i < 3006 then (if i < 3005 then 4 else 3) else (if i < 3007 then 3 else 2)))))) else (if i < 3040 then (if i < 3024 then (if i < 3016 then (if i < 3012 then (if i < 3010 then (if i < 3009 then 14 else 9) else (if i < 3011 then 9 else 6)) else (if i < 3014 then (if i < 3013 then 9 else 6) else (if i < 3015 then 6 else 4))) else (if i < 3020 then (if i < 3018 then (if i < 3017 then 9 else 6) else (if i < 3019 then 6 else 4)) else (if i < 3022 then (if i < 3021 then 6 else 4) else (if i < 3023 then 4 else 3)))) else (if i < 3032 then (if i < 3028 then (if i < 3026 then (if i < 3025 then 9 else 6) else (if i < 3027 then 6 else 4)) else (if i < 3030 then (if i < 3029 then 6 else 4) else (if i < 3031 then 4 else 3))) else (if i < 3036 then (if i < 3034 then (if i < 3033 then 6 else 4) else (if i < 3035 then 4 else 3)) else (if i < 3038 then (if i < 3037 then 4 else 3) else (if i < 3039 then 3 else 2))))) else (if i < 3056 then (if i < 3048 then (if i < 3044 then (if i < 3042 then (if i < 3041 then 9 else 6) else (if i < 3043 then 6 else 4)) else (if i < 3046 then (if i < 3045 then 6 else 4) else (if i < 3047 then 4 else 3))) else (if i < 3052 then (if i < 3050 then (if i < 3049 then 6 else 4) else (if i < 3051 then 4 else 3)) else (if i < 3054 then (if i < 3053 then 4 else 3) else (if i < 3055 then 3 else 2)))) else (if i < 3064 then (if i < 3060 then (if i < 3058 then (if i < 3057 then 6 else 4) else (if i < 3059 then 4 else 3)) else (if i < 3062 then (if i < 3061 then 4 else 3) else (if i < 3063 then 3 else 2))) else (if i < 3068 then (if i < 3066 then (if i < 3065 then 4 else 3) else (if i < 3067 then 3 else 2)) else (if i < 3070 then (if i < 3069 then 3 else 2) else (if i < 3071 then 2 else 1)))))))))) else (if i < 3584 then (if i < 3328 then (if i < 3200 then (if i < 3136 then (if i < 3104 then (if i < 3088 then (if i < 3080 then (if i < 3076 then (if i < 3074 then (if i < 3073 then 79 else 78) else (if i < 3075 then 73 else 43)) else (if i < 3078 then (if i < 3077 then 67 else 39) else (if i < 3079 then 42 else 22))) else (if i < 3084 then (if i < 3082 then (if i < 3081 then 62 else 36) else (if i < 3083 then 41 else 20)) else (if i < 3086 then (if i < 3085 then 38 else 21) else (if i < 3087 then 21 else 11)))) else (if i < 3096 then (if i < 3092 then (if i < 3090 then (if i < 3089 then 54 else 29) else (if i < 3091 then 30 else 15)) else (if i < 3094 then (if i < 3093 then 31 else 16) else (if i < 3095 then 16 else 8))) else (if i < 3100 then (if i < 3098 then (if i < 3097 then 32 else 17) else (if i < 3099 then 17 else 9)) else (if i < 3102 then (if i < 3101 then 17 else 9) else (if i < 3103 then 9 else 5))))) else (if i < 3120 then (if i < 3112 then (if i < 3108 then (if i < 3106 then (if i < 3105 then 54 else 29) else (if i < 3107 then 30 else 15)) else (if i < 3110 then (if i < 3109 then 31 else 16) else (if i < 3111 then 16 else 8))) else (if i < 3116 then (if i < 3114 then (if i < 3113 then 32 else 17) else (if i < 3115 then 17 else 9)) else (if i < 3118 then (if i < 3117 then 17 else 9) else (if i < 3119 then 9 else 5)))) else (if i < 3128 then (if i < 3124 then (if i < 3122 then (if i < 3121 then 33 else 18) else (if i < 3123 then 18 else 10)) else (if i < 3126 then (if i < 3125 then 18 else 10) else (if i < 3127 then 10 else 6))) else (if i < 3132 then (if i < 3130 then (if i < 3129 then 18 else 10) else (if i < 3131 then 10 else 6)) else (if i < 3134 then (if i < 3133 then 10 else 6) else (if i < 3135 then 6 else 4)))))) else (if i < 3168 then (if i < 3152 then (if i < 3144 then (if i < 3140 then (if i < 3138 then (if i < 3137 then 50 else 29) else (if i < 3139 then 29 else 15)) else (if i < 3142 then (if i < 3141 then 34 else 16) else (if i < 3143 then 16 else 8))) else (if i < 3148 then (if i < 3146 then (if i < 3145 then 35 else 17) else (if i < 3147 then 17 else 9)) else (if i < 3150 then (if i < 3149 then 17 else 9) else (if i < 3151 then 9 else 5)))) else (if i < 3160 then (if i < 3156 then (if i < 3154 then (if i < 3153 then 32 else 18) else (if i < 3155 then 18 else 10)) else (if i < 3158 then (if i < 3157 then 18 else 10) else (if i < 3159 then 10 else 6))) else (if i < 3164 then (if i < 3162 then (if i < 3161 then 18 else 10) else (if i < 3163 then 10 else 6)) else (if i < 3166 then (if i < 3165 then 10 else 6) else (if i < 3167 then 6 else 4))))) else (if i < 3184 then (if i < 3176 then (if i < 3172 then (if i < 3170 then (if i < 3169 then 32 else 18) else (if i < 3171 then 18 else 10)) else (if i < 3174 then (if i < 3173 then 18 else 10) else (if i < 3175 then 10 else 6))) else (if i < 3180 then (if i < 3178 then (if i < 3177 then 18 else 10) else (if i < 3179 then 10 else 6)) else (if i < 3182 then (if i < 3181 then 10 else 6) else (if i < 3183 then 6 else 4)))) else (if i < 3192 then (if i < 3188 then (if i < 3186 then (if i < 3185 then 18 else 10) else (if i < 3187 then 10 else 6)) else (if i < 3190 then (if i < 3189 then 10 else 6) else (if i < 3191 then 6 else 4))) else (if i < 3196 then (if i < 3194 then (if i < 3193 then 10 else 6) else (if i < 3195 then 6 else 4)) else (if i < 3198 then (if i < 3197 then 6 else 4) else (if i < 3199 then 4 else 3))))))) else (if i < 3264 then (if i < 3232 then (if i < 3216 then (if i < 3208 then (if i < 3204 then (if i < 3202 then (if i < 3201 then 47 else 36) else (if i < 3203 then 29 else 15)) else (if i < 3206 then (if i < 3205 then 29 else 15) else (if i < 3207 then 16 else 8))) else (if i < 3212 then (if i < 3210 then (if i < 3209 then 34 else 19) else (if i < 3211 then 17 else 9)) else (if i < 3214 then (if i < 3213 then 17 else 9) else (if i < 3215 then 9 else 5)))) else (if i < 3224 then (if i < 3220 then (if i < 3218 then (if i < 3217 then 31 else 17) else (if i < 3219 then 18 else 10)) else (if i < 3222 then (if i < 3221 then 18 else 10) else (if i < 3223 then 10 else 6))) else (if i < 3228 then (if i < 3226 then (if i < 3225 then 18 else 10) else (if i < 3227 then 10 else 6)) else (if i < 3230 then (if i < 3229 then 10 else 6) else (if i < 3231 then 6 else 4))))) else (if i < 3248 then (if i < 3240 then (if i < 3236 then (if i < 3234 then (if i < 3233 then 31 else 17) else (if i < 3235 then 18 else 10)) else (if i < 3238 then (if i < 3237 then 18 else 10) else (if i < 3239 then 10 else 6))) else (if i < 3244 then (if i < 3242 then (if i < 3241 then 18 else 10) else (if i < 3243 then 10 else 6)) else (if i < 3246 then (if i < 3245 then 10 else 6) else (if i < 3247 then 6 else 4)))) else (if i < 3256 then (if i < 3252 then (if i < 3250 then (if i < 3249 then 18 else 10) else (if i < 3251 then 10 else 6)) else (if i < 3254 then (if i < 3253 then 10 else 6) else (if i < 3255 then 6 else 4))) else (if i < 3260 then (if i < 3258 then (if i < 3257 then 10 else 6) else (if i < 3259 then 6 else 4)) else (if i < 3262 then (if i < 3261 then 6 else 4) else (if i < 3263 then 4 else 3)))))) else (if i < 3296 then (if i < 3280 then (if i < 3272 then (if i < 3268 then (if i < 3266 then (if i < 3265 then 28 else 17) else (if i < 3267 then 17 else 10)) else (if i < 3270 then (if i < 3269 then 17 else 10) else (if i < 3271 then 10 else 6))) else (if i < 3276 then (if i < 3274 then (if i < 3273 then 17 else 10) else (if i < 3275 then 10 else 6)) else (if i < 3278 then (if i < 3277 then 10 else 6) else (if i < 3279 then 6 else 4)))) else (if i < 3288 then (if i < 3284 then (if i < 3282 then (if i < 3281 then 17 else 10) else (if i < 3283 then 10 else 6)) else (if i < 3286 then (if i < 3285 then 10 else 6) else (if i < 3287 then 6 else 4))) else (if i < 3292 then (if i < 3290 then (if i < 3289 then 10 else 6) else (if i < 3291 then 6 else 4)) else (if i < 3294 then (if i < 3293 then 6 else 4) else (if i < 3295 then 4 else 3))))) else (if i < 3312 then (if i < 3304 then (if i < 3300 then (if i < 3298 then (if i < 3297 then 17 else 10) else (if i < 3299 then 10 else 6)) else (if i < 3302 then (if i < 3301 then 10 else 6) else (if i < 3303 then 6 else 4))) else (if i < 3308 then (if i < 3306 then (if i < 3305 then 10 else 6) else (if i < 3307 then 6 else 4)) else (if i < 3310 then (if i < 3309 then 6 else 4) else (if i < 3311 then 4 else 3)))) else (if i < 3320 then (if i < 3316 then (if i < 3314 then (if i < 3313 then 10 else 6) else (if i < 3315 then 6 else 4)) else (if i < 3318 then (if i < 3317 then 6 else 4) else (if i < 3319 then 4 else 3))) else (if i < 3324 then (if i < 3322 then (if i < 3321 then 6 else 4) else (if i < 3323 then 4 else 3)) else (if i < 3326 then (if i < 3325 then 4 else 3) else (if i < 3327 then 3 else 2)))))))) else (if i < 3456 then (if i < 3392 then (if i < 3360 then (if i < 3344 then (if i < 3336 then (if i < 3332 then (if i < 3330 then (if i < 3329 then 45 else 39) else (if i < 3331 then 40 else 20)) else (if i < 3334 then (if i < 3333 then 29 else 15) else (if i < 3335 then 16 else 8))) else (if i < 3340 then (if i < 3338 then (if i < 3337 then 29 else 15) else (if i < 3339 then 16 else 8)) else (if i < 3342 then (if i < 3341 then 17 else 9) else (if i < 3343 then 9 else 5)))) else (if i < 3352 then (if i < 3348 then (if i < 3346 then (if i < 3345 then 30 else 16) else (if i < 3347 then 17 else 9)) else (if i < 3350 then (if i < 3349 then 18 else 10) else (if i < 3351 then 10 else 6))) else (if i < 3356 then (if i < 3354 then (if i < 3353 then 18 else 10) else (if i < 3355 then 10 else 6)) else (if i < 3358 then (if i < 3357 then 10 else 6) else (if i < 3359 then 6 else 4))))) else (if i < 3376 then (if i < 3368 then (if i < 3364 then (if i < 3362 then (if i < 3361 then 30 else 16) else (if i < 3363 then 17 else 9)) else (if i < 3366 then (if i < 3365 then 18 else 10) else (if i < 3367 then 10 else 6))) else (if i < 3372 then (if i < 3370 then (if i < 3369 then 18 else 10) else (if i < 3371 then 10 else 6)) else (if i < 3374 then (if i < 3373 then 10 else 6) else (if i < 3375 then 6 else 4)))) else (if i < 3384 then (if i < 3380 then (if i < 3378 then (if i < 3377 then 18 else 10) else (if i < 3379 then 10 else 6)) else (if i < 3382 then (if i < 3381 then 10 else 6) else (if i < 3383 then 6 else 4))) else (if i < 3388 then (if i < 3386 then (if i < 3385 then 10 else 6) else (if i < 3387 then 6 else 4)) else (if i < 3390 then (if i < 3389 then 6 else 4) else (if i < 3391 then 4 else 3)))))) else (if i < 3424 then (if i < 3408 then (if i < 3400 then (if i < 3396 then (if i < 3394 then (if i < 3393 then 27 else 16) else (if i < 3395 then 16 else 9)) else (if i < 3398 then (if i < 3397 then 17 else 10) else (if i < 3399 then 10 else 6))) else (if i < 3404 then (if i < 3402 then (if i < 3401 then 17 else 10) else (if i < 3403 then 10 else 6)) else (if i < 3406 then (if i < 3405 then 10 else 6) else (if i < 3407 then 6 else 4)))) else (if i < 3416 then (if i < 3412 then (if i < 3410 then (if i < 3409 then 17 else 10) else (if i < 3411 then 10 else 6)) else (if i < 3414 then (if i < 3413 then 10 else 6) else (if i < 3415 then 6 else 4))) else (if i < 3420 then (if i < 3418 then (if i < 3417 then 10 else 6) else (if i < 3419 then 6 else 4)) else (if i < 3422 then (if i < 3421 then 6 else 4) else (if i < 3423 then 4 else 3))))) else (if i < 3440 then (if i < 3432 then (if i < 3428 then (if i < 3426 then (if i < 3425 then 17 else 10) else (if i < 3427 then 10 else 6)) else (if i < 3430 then (if i < 3429 then 10 else 6) else (if i < 3431 then 6 else 4))) else (if i < 3436 then (if i < 3434 then (if i < 3433 then 10 else 6) else (if i < 3435 then 6 else 4)) else (if i < 3438 then (if i < 3437 then 6 else 4) else (if i < 3439 then 4 else 3)))) else (if i < 3448 then (if i < 3444 then (if i < 3442 then (if i < 3441 then 10 else 6) else (if i < 3443 then 6 else 4)) else (if i < 3446 then (if i < 3445 then 6 else 4) else (if i < 3447 then 4 else 3))) else (if i < 3452 then (if i < 3450 then (if i < 3449 then 6 else 4) else (if i < 3451 then 4 else 3)) else (if i < 3454 then (if i < 3453 then 4 else 3) else (if i < 3455 then 3 else 2))))))) else (if i < 3520 then (if i < 3488 then (if i < 3472 then (if i < 3464 then (if i < 3460 then (if i < 3458 then (if i < 3457 then 25 else 21) else (if i < 3459 then 16 else 9)) else (if i < 3462 then (if i < 3461 then 16 else 9) else (if i < 3463 then 10 else 6))) else (if i < 3468 then (if i < 3466 then (if i < 3465 then 16 else 9) else (if i < 3467 then 10 else 6)) else (if i < 3470 then (if i < 3469 then 10 else 6) else (if i < 3471 then 6 else 4)))) else (if i < 3480 then (if i < 3476 then (if i < 3474 then (if i < 3473 then 16 else 9) else (if i < 3475 then 10 else 6)) else (if i < 3478 then (if i < 3477 then 10 else 6) else (if i < 3479 then 6 else 4))) else (if i < 3484 then (if i < 3482 then (if i < 3481 then 10 else 6) else (if i < 3483 then 6 else 4)) else (if i < 3486 then (if i < 3485 then 6 else 4) else (if i < 3487 then 4 else 3))))) else (if i < 3504 then (if i < 3496 then (if i < 3492 then (if i < 3490 then (if i < 3489 then 16 else 9) else (if i < 3491 then 10 else 6)) else (if i < 3494 then (if i < 3493 then 10 else 6) else (if i < 3495 then 6 else 4))) else (if i < 3500 then (if i < 3498 then (if i < 3497 then 10 else 6) else (if i < 3499 then 6 else 4)) else (if i < 3502 then (if i < 3501 then 6 else 4) else (if i < 3503 then 4 else 3)))) else (if i < 3512 then (if i < 3508 then (if i < 3506 then (if i < 3505 then 10 else 6) else (if i < 3507 then 6 else 4)) else (if i < 3510 then (if i < 3509 then 6 else 4) else (if i < 3511 then 4 else 3))) else (if i < 3516 then (if i < 3514 then (if i < 3513 then 6 else 4) else (if i < 3515 then 4 else 3)) else (if i < 3518 then (if i < 3517 then 4 else 3) else (if i < 3519 then 3 else 2)))))) else (if i < 3552 then (if i < 3536 then (if i < 3528 then (if i < 3524 then (if i < 3522 then (if i < 3521 then 14 else 9) else (if i < 3523 then 9 else 6)) else (if i < 3526 then (if i < 3525 then 9 else 6) else (if i < 3527 then 6 else 4))) else (if i < 3532 then (if i < 3530 then (if i < 3529 then 9 else 6) else (if i < 3531 then 6 else 4)) else (if i < 3534 then (if i < 3533 then 6 else 4) else (if i < 3535 then 4 else 3)))) else (if i < 3544 then (if i < 3540 then (if i < 3538 then (if i < 3537 then 9 else 6) else (if i < 3539 then 6 else 4)) else (if i < 3542 then (if i < 3541 then 6 else 4) else (if i < 3543 then 4 else 3))) else (if i < 3548 then (if i < 3546 then (if i < 3545 then 6 else 4) else (if i < 3547 then 4 else 3)) else (if i < 3550 then (if i < 3549 then 4 else 3) else (if i < 3551 then 3 else 2))))) else (if i < 3568 then (if i < 3560 then (if i < 3556 then (if i < 3554 then (if i < 3553 then 9 else 6) else (if i < 3555 then 6 else 4)) else (if i < 3558 then (if i < 3557 then 6 else 4) else (if i < 3559 then 4 else 3))) else (if i < 3564 then (if i < 3562 then (if i < 3561 then 6 else 4) else (if i < 3563 then 4 else 3)) else (if i < 3566 then (if i < 3565 then 4 else 3) else (if i < 3567 then 3 else 2)))) else (if i < 3576 then (if i < 3572 then (if i < 3570 then (if i < 3569 then 6 else 4) else (if i < 3571 then 4 else 3)) else (if i < 3574 then (if i < 3573 then 4 else 3) else (if i < 3575 then 3 else 2))) else (if i < 3580 then (if i < 3578 then (if i < 3577 then 4 else 3) else (if i < 3579 then 3 else 2)) else (if i < 3582 then (if i < 3581 then 3 else 2) else (if i < 3583 then 2 else 1))))))))) else (if i < 3840 then (if i < 3712 then (if i < 3648 then (if i < 3616 then (if i < 3600 then (if i < 3592 then (if i < 3588 then (if i < 3586 then (if i < 3585 then 44 else 43) else (if i < 3587 then 39 else 22)) else (if i < 3590 then (if i < 3589 then 36 else 20) else (if i < 3591 then 21 else 11))) else (if i < 3596 then (if i < 3594 then (if i < 3593 then 29 else 15) else (if i < 3595 then 16 else 8)) else (if i < 3598 then (if i < 3597 then 17 else 9) else (if i < 3599 then 9 else 5)))) else (if i < 3608 then (if i < 3604 then (if i < 3602 then (if i < 3601 then 29 else 15) else (if i < 3603 then 16 else 8)) else (if i < 3606 then (if i < 3605 then 17 else 9) else (if i < 3607 then 9 else 5))) else (if i < 3612 then (if i < 3610 then (if i < 3609 then 18 else 10) else (if i < 3611 then 10 else 6)) else (if i < 3614 then (if i < 3613 then 10 else 6) else (if i < 3615 then 6 else 4))))) else (if i < 3632 then (if i < 3624 then (if i < 3620 then (if i < 3618 then (if i < 3617 then 29 else 15) else (if i < 3619 then 16 else 8)) else (if i < 3622 then (if i < 3621 then 17 else 9) else (if i < 3623 then 9 else 5))) else (if i < 3628 then (if i < 3626 then (if i < 3625 then 18 else 10) else (if i < 3627 then 10 else 6)) else (if i < 3630 then (if i < 3629 then 10 else 6) else (if i < 3631 then 6 else 4)))) else (if i < 3640 then (if i < 3636 then (if i < 3634 then (if i < 3633 then 18 else 10) else (if i < 3635 then 10 else 6)) else (if i < 3638 then (if i < 3637 then 10 else 6) else (if i < 3639 then 6 else 4))) else (if i < 3644 then (if i < 3642 then (if i < 3641 then 10 else 6) else (if i < 3643 then 6 else 4)) else (if i < 3646 then (if i < 3645 then 6 else 4) else (if i < 3647 then 4 else 3)))))) else (if i < 3680 then (if i < 3664 then (if i < 3656 then (if i < 3652 then (if i < 3650 then (if i < 3649 then 26 else 15) else (if i < 3651 then 15 else 8)) else (if i < 3654 then (if i < 3653 then 19 else 9) else (if i < 3655 then 9 else 5))) else (if i < 3660 then (if i < 3658 then (if i < 3657 then 17 else 10) else (if i < 3659 then 10 else 6)) else (if i < 3662 then (if i < 3661 then 10 else 6) else (if i < 3663 then 6 else 4)))) else (if i < 3672 then (if i < 3668 then (if i < 3666 then (if i < 3665 then 17 else 10) else (if i < 3667 then 10 else 6)) else (if i < 3670 then (if i < 3669 then 10 else 6) else (if i < 3671 then 6 else 4))) else (if i < 3676 then (if i < 3674 then (if i < 3673 then 10 else 6) else (if i < 3675 then 6 else 4)) else (if i < 3678 then (if i < 3677 then 6 else 4) else (if i < 3679 then 4 else 3))))) else (if i < 3696 then (if i < 3688 then (if i < 3684 then (if i < 3682 then (if i < 3681 then 17 else 10) else (if i < 3683 then 10 else 6)) else (if i < 3686 then (if i < 3685 then 10 else 6) else (if i < 3687 then 6 else 4))) else (if i < 3692 then (if i < 3690 then (if i < 3689 then 10 else 6) else (if i < 3691 then 6 else 4)) else (if i < 3694 then (if i < 3693 then 6 else 4) else (if i < 3695 then 4 else 3)))) else (if i < 3704 then (if i < 3700 then (if i < 3698 then (if i < 3697 then 10 else 6) else (if i < 3699 then 6 else 4)) else (if i < 3702 then (if i < 3701 then 6 else 4) else (if i < 3703 then 4 else 3))) else (if i < 3708 then (if i < 3706 then (if i < 3705 then 6 else 4) else (if i < 3707 then 4 else 3)) else (if i < 3710 then (if i < 3709 then 4 else 3) else (if i < 3711 then 3 else 2))))))) else (if i < 3776 then (if i < 3744 then (if i < 3728 then (if i < 3720 then (if i < 3716 then (if i < 3714 then (if i < 3713 then 24 else 20) else (if i < 3715 then 15 else 8)) else (if i < 3718 then (if i < 3717 then 15 else 8) else (if i < 3719 then 9 else 5))) else (if i < 3724 then (if i < 3722 then (if i < 3721 then 16 else 9) else (if i < 3723 then 10 else 6)) else (if i < 3726 then (if i < 3725 then 10 else 6) else (if i < 3727 then 6 else 4)))) else (if i < 3736 then (if i < 3732 then (if i < 3730 then (if i < 3729 then 16 else 9) else (if i < 3731 then 10 else 6)) else (if i < 3734 then (if i < 3733 then 10 else 6) else (if i < 3735 then 6 else 4))) else (if i < 3740 then (if i < 3738 then (if i < 3737 then 10 else 6) else (if i < 3739 then 6 else 4)) else (if i < 3742 then (if i < 3741 then 6 else 4) else (if i < 3743 then 4 else 3))))) else (if i < 3760 then (if i < 3752 then (if i < 3748 then (if i < 3746 then (if i < 3745 then 16 else 9) else (if i < 3747 then 10 else 6)) else (if i < 3750 then (if i < 3749 then 10 else 6) else (if i < 3751 then 6 else 4))) else (if i < 3756 then (if i < 3754 then (if i < 3753 then 10 else 6) else (if i < 3755 then 6 else 4)) else (if i < 3758 then (if i < 3757 then 6 else 4) else (if i < 3759 then 4 else 3)))) else (if i < 3768 then (if i < 3764 then (if i < 3762 then (if i < 3761 then 10 else 6) else (if i < 3763 then 6 else 4)) else (if i < 3766 then (if i < 3765 then 6 else 4) else (if i < 3767 then 4 else 3))) else (if i < 3772 then (if i < 3770 then (if i < 3769 then 6 else 4) else (if i < 3771 then 4 else 3)) else (if i < 3774 then (if i < 3773 then 4 else 3) else (if i < 3775 then 3 else 2)))))) else (if i < 3808 then (if i < 3792 then (if i < 3784 then (if i < 3780 then (if i < 3778 then (if i < 3777 then 14 else 9) else (if i < 3779 then 9 else 6)) else (if i < 3782 then (if i < 3781 then 9 else 6) else (if i < 3783 then 6 else 4))) else (if i < 3788 then (if i < 3786 then (if i < 3785 then 9 else 6) else (if i < 3787 then 6 else 4)) else (if i < 3790 then (if i < 3789 then 6 else 4) else (if i < 3791 then 4 else 3)))) else (if i < 3800 then (if i < 3796 then (if i < 3794 then (if i < 3793 then 9 else 6) else (if i < 3795 then 6 else 4)) else (if i < 3798 then (if i < 3797 then 6 else 4) else (if i < 3799 then 4 else 3))) else (if i < 3804 then (if i < 3802 then (if i < 3801 then 6 else 4) else (if i < 3803 then 4 else 3)) else (if i < 3806 then (if i < 3805 then 4 else 3) else (if i < 3807 then 3 else 2))))) else (if i < 3824 then (if i < 3816 then (if i < 3812 then (if i < 3810 then (if i < 3809 then 9 else 6) else (if i < 3811 then 6 else 4)) else (if i < 3814 then (if i < 3813 then 6 else 4) else (if i < 3815 then 4 else 3))) else (if i < 3820 then (if i < 3818 then (if i < 3817 then 6 else 4) else (if i < 3819 then 4 else 3)) else (if i < 3822 then (if i < 3821 then 4 else 3) else (if i < 3823 then 3 else 2)))) else (if i < 3832 then (if i < 3828 then (if i < 3826 then (if i < 3825 then 6 else 4) else (if i < 3827 then 4 else 3)) else (if i < 3830 then (if i < 3829 then 4 else 3) else (if i < 3831 then 3 else 2))) else (if i < 3836 then (if i < 3834 then (if i < 3833 then 4 else 3) else (if i < 3835 then 3 else 2)) else (if i < 3838 then (if i < 3837 then 3 else 2) else (if i < 3839 then 2 else 1)))))))) else (if i < 3968 then (if i < 3904 then (if i < 3872 then (if i < 3856 then (if i < 3848 then (if i < 3844 then (if i < 3842 then (if i < 3841 then 23 else 22) else (if i < 3843 then 20 else 11)) else (if i < 3846 then (if i < 3845 then 15 else 8) else (if i < 3847 then 9 else 5))) else (if i < 3852 then (if i < 3850 then (if i < 3849 then 15 else 8) else (if i < 3851 then 9 else 5)) else (if i < 3854 then (if i < 3853 then 10 else 6) else (if i < 3855 then 6 else 4)))) else (if i < 3864 then (if i < 3860 then (if i < 3858 then (if i < 3857 then 15 else 8) else (if i < 3859 then 9 else 5)) else (if i < 3862 then (if i < 3861 then 10 else 6) else (if i < 3863 then 6 else 4))) else (if i < 3868 then (if i < 3866 then (if i < 3865 then 10 else 6) else (if i < 3867 then 6 else 4)) else (if i < 3870 then (if i < 3869 then 6 else 4) else (if i < 3871 then 4 else 3))))) else (if i < 3888 then (if i < 3880 then (if i < 3876 then (if i < 3874 then (if i < 3873 then 15 else 8) else (if i < 3875 then 9 else 5)) else (if i < 3878 then (if i < 3877 then 10 else 6) else (if i < 3879 then 6 else 4))) else (if i < 3884 then (if i < 3882 then (if i < 3881 then 10 else 6) else (if i < 3883 then 6 else 4)) else (if i < 3886 then (if i < 3885 then 6 else 4) else (if i < 3887 then 4 else 3)))) else (if i < 3896 then (if i < 3892 then (if i < 3890 then (if i < 3889 then 10 else 6) else (if i < 3891 then 6 else 4)) else (if i < 3894 then (if i < 3893 then 6 else 4) else (if i < 3895 then 4 else 3))) else (if i < 3900 then (if i < 3898 then (if i < 3897 then 6 else 4) else (if i < 3899 then 4 else 3)) else (if i < 3902 then (if i < 3901 then 4 else 3) else (if i < 3903 then 3 else 2)))))) else (if i < 3936 then (if i < 3920 then (if i < 3912 then (if i < 3908 then (if i < 3906 then (if i < 3905 then 13 else 8) else (if i < 3907 then 8 else 5)) else (if i < 3910 then (if i < 3909 then 9 else 6) else (if i < 3911 then 6 else 4))) else (if i < 3916 then (if i < 3914 then (if i < 3913 then 9 else 6) else (if i < 3915 then 6 else 4)) else (if i < 3918 then (if i < 3917 then 6 else 4) else (if i < 3919 then 4 else 3)))) else (if i < 3928 then (if i < 3924 then (if i < 3922 then (if i < 3921 then 9 else 6) else (if i < 3923 then 6 else 4)) else (if i < 3926 then (if i < 3925 then 6 else 4) else (if i < 3927 then 4 else 3))) else (if i < 3932 then (if i < 3930 then (if i < 3929 then 6 else 4) else (if i < 3931 then 4 else 3)) else (if i < 3934 then (if i < 3933 then 4 else 3) else (if i < 3935 then 3 else 2))))) else (if i < 3952 then (if i < 3944 then (if i < 3940 then (if i < 3938 then (if i < 3937 then 9 else 6) else (if i < 3939 then 6 else 4)) else (if i < 3942 then (if i < 3941 then 6 else 4) else (if i < 3943 then 4 else 3))) else (if i < 3948 then (if i < 3946 then (if i < 3945 then 6 else 4) else (if i < 3947 then 4 else 3)) else (if i < 3950 then (if i < 3949 then 4 else 3) else (if i < 3951 then 3 else 2)))) else (if i < 3960 then (if i < 3956 then (if i < 3954 then (if i < 3953 then 6 else 4) else (if i < 3955 then 4 else 3)) else (if i < 3958 then (if i < 3957 then 4 else 3) else (if i < 3959 then 3 else 2))) else (if i < 3964 then (if i < 3962 then (if i < 3961 then 4 else 3) else (if i < 3963 then 3 else 2)) else (if i < 3966 then (if i < 3965 then 3 else 2) else (if i < 3967 then 2 else 1))))))) else (if i < 4032 then (if i < 4000 then (if i < 3984 then (if i < 3976 then (if i < 3972 then (if i < 3970 then (if i < 3969 then 12 else 11) else (if i < 3971 then 8 else 5)) else (if i < 3974 then (if i < 3973 then 8 else 5) else (if i < 3975 then 6 else 4))) else (if i < 3980 then (if i < 3978 then (if i < 3977 then 8 else 5) else (if i < 3979 then 6 else 4)) else (if i < 3982 then (if i < 3981 then 6 else 4) else (if i < 3983 then 4 else 3)))) else (if i < 3992 then (if i < 3988 then (if i < 3986 then (if i < 3985 then 8 else 5) else (if i < 3987 then 6 else 4)) else (if i < 3990 then (if i < 3989 then 6 else 4) else (if i < 3991 then 4 else 3))) else (if i < 3996 then (if i < 3994 then (if i < 3993 then 6 else 4) else (if i < 3995 then 4 else 3)) else (if i < 3998 then (if i < 3997 then 4 else 3) else (if i < 3999 then 3 else 2))))) else (if i < 4016 then (if i < 4008 then (if i < 4004 then (if i < 4002 then (if i < 4001 then 8 else 5) else (if i < 4003 then 6 else 4)) else (if i < 4006 then (if i < 4005 then 6 else 4) else (if i < 4007 then 4 else 3))) else (if i < 4012 then (if i < 4010 then (if i < 4009 then 6 else 4) else (if i < 4011 then 4 else 3)) else (if i < 4014 then (if i < 4013 then 4 else 3) else (if i < 4015 then 3 else 2)))) else (if i < 4024 then (if i < 4020 then (if i < 4018 then (if i < 4017 then 6 else 4) else (if i < 4019 then 4 else 3)) else (if i < 4022 then (if i < 4021 then 4 else 3) else (if i < 4023 then 3 else 2))) else (if i < 4028 then (if i < 4026 then (if i < 4025 then 4 else 3) else (if i < 4027 then 3 else 2)) else (if i < 4030 then (if i < 4029 then 3 else 2) else (if i < 4031 then 2 else 1)))))) else (if i < 4064 then (if i < 4048 then (if i < 4040 then (if i < 4036 then (if i < 4034 then (if i < 4033 then 7 else 5) else (if i < 4035 then 5 else 4)) else (if i < 4038 then (if i < 4037 then 5 else 4) else (if i < 4039 then 4 else 3))) else (if i < 4044 then (if i < 4042 then (if i < 4041 then 5 else 4) else (if i < 4043 then 4 else 3)) else (if i < 4046 then (if i < 4045 then 4 else 3) else (if i < 4047 then 3 else 2)))) else (if i < 4056 then (if i < 4052 then (if i < 4050 then (if i < 4049 then 5 else 4) else (if i < 4051 then 4 else 3)) else (if i < 4054 then (if i < 4053 then 4 else 3) else (if i < 4055 then 3 else 2))) else (if i < 4060 then (if i < 4058 then (if i < 4057 then 4 else 3) else (if i < 4059 then 3 else 2)) else (if i < 4062 then (if i < 4061 then 3 else 2) else (if i < 4063 then 2 else 1))))) else (if i < 4080 then (if i < 4072 then (if i < 4068 then (if i < 4066 then (if i < 4065 then 5 else 4) else (if i < 4067 then 4 else 3)) else (if i < 4070 then (if i < 4069 then 4 else 3) else (if i < 4071 then 3 else 2))) else (if i < 4076 then (if i < 4074 then (if i < 4073 then 4 else 3) else (if i < 4075 then 3 else 2)) else (if i < 4078 then (if i < 4077 then 3 else 2) else (if i < 4079 then 2 else 1)))) else (if i < 4088 then (if i < 4084 then (if i < 4082 then (if i < 4081 then 4 else 3) else (if i < 4083 then 3 else 2)) else (if i < 4086 then (if i < 4085 then 3 else 2) else (if i < 4087 then 2 else 1))) else (if i < 4092 then (if i < 4090 then (if i < 4089 then 3 else 2) else (if i < 4091 then 2 else 1)) else (if i < 4094 then (if i < 4093 then 2 else 1) else (if i < 4095 then 1 else 0))))))))))))

def classOf (S : State) : Q := classCode (encode S)

def qsuccValues (i : ℕ) : List (Q × ℕ) := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [(0, 1)] else [(0, 1), (1, 2)])) else (if i < 5 then (if i < 4 then [(0, 1), (1, 3), (2, 3)] else [(0, 1), (1, 4), (2, 6), (3, 4)]) else (if i < 6 then [(4, 5)] else [(0, 1), (1, 5), (2, 10), (3, 10), (4, 5)]))) else (if i < 10 then (if i < 8 then [(4, 5), (5, 6)] else (if i < 9 then [(4, 1), (5, 2), (6, 4)] else [(4, 5), (5, 1), (6, 5)])) else (if i < 12 then (if i < 11 then [(0, 1), (1, 6), (2, 15), (3, 20), (4, 15), (6, 6)] else [(4, 1), (5, 6)]) else (if i < 13 then [(4, 1), (5, 7), (6, 4), (7, 1), (8, 5), (11, 1)] else [(4, 1), (5, 3), (6, 4), (7, 1), (8, 2), (9, 4)])))) else (if i < 21 then (if i < 17 then (if i < 15 then [(4, 5), (5, 6), (6, 5), (7, 1), (9, 6)] else (if i < 16 then [(5, 1), (6, 2), (8, 2), (9, 2), (10, 3)] else [(4, 1), (5, 2), (6, 5), (8, 1), (9, 2), (10, 4)])) else (if i < 19 then (if i < 18 then [(4, 5), (5, 1), (6, 10), (9, 2), (10, 5)] else [(0, 1), (1, 7), (2, 21), (3, 35), (4, 35), (6, 21), (10, 7)]) else (if i < 20 then [(6, 4), (9, 4), (10, 3)] else [(5, 2), (6, 1), (8, 2), (9, 4), (11, 1)]))) else (if i < 25 then (if i < 23 then (if i < 22 then [(4, 1), (5, 6), (6, 1), (9, 6), (11, 1)] else [(5, 3), (6, 1), (8, 5), (11, 2)]) else (if i < 24 then [(5, 3), (6, 2), (8, 8), (9, 5), (10, 3), (11, 2), (12, 1), (13, 1), (15, 4), (20, 1), (22, 1)] else [(5, 2), (6, 2), (8, 4), (9, 6), (10, 3), (11, 1), (12, 1), (14, 1), (15, 2), (16, 3), (20, 1)])) else (if i < 27 then (if i < 26 then [(4, 1), (5, 7), (6, 5), (7, 1), (8, 5), (9, 7), (10, 4), (11, 1), (12, 1), (14, 1), (16, 5), (21, 1)] else [(5, 1), (6, 2), (8, 3), (9, 4), (10, 3), (13, 1), (14, 1), (15, 2), (17, 3), (19, 1)]) else (if i < 28 then [(4, 1), (5, 3), (6, 5), (7, 1), (8, 2), (9, 7), (10, 4), (13, 1), (14, 1), (16, 2), (17, 4)] else [(4, 5), (5, 6), (6, 10), (7, 1), (9, 12), (10, 5), (14, 2), (17, 6)]))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then [(8, 1), (9, 2), (10, 3), (15, 2), (16, 2), (17, 2), (18, 2)] else (if i < 31 then [(5, 1), (6, 2), (8, 2), (9, 3), (10, 5), (15, 1), (16, 2), (17, 2), (18, 3)] else [(4, 1), (5, 2), (6, 6), (8, 1), (9, 4), (10, 9), (16, 2), (17, 2), (18, 4)])) else (if i < 34 then (if i < 33 then [(4, 5), (5, 1), (6, 15), (9, 3), (10, 15), (17, 3), (18, 5)] else [(0, 1), (1, 8), (2, 28), (3, 56), (4, 70), (6, 56), (10, 28), (18, 8)]) else (if i < 35 then [(9, 2), (10, 5), (16, 2), (17, 3), (18, 2), (19, 1)] else [(10, 9), (17, 6), (18, 2)]))) else (if i < 39 then (if i < 37 then [(8, 2), (9, 3), (10, 1), (15, 2), (17, 3), (19, 1), (20, 1), (21, 1)] else (if i < 38 then [(6, 4), (9, 4), (10, 7), (17, 4), (18, 3), (19, 1)] else [(4, 1), (5, 6), (6, 2), (9, 12), (10, 1), (11, 1), (17, 6), (21, 2)])) else (if i < 41 then (if i < 40 then [(8, 2), (9, 3), (10, 1), (11, 1), (15, 2), (16, 3), (20, 1), (21, 1), (22, 1)] else [(9, 4), (10, 1), (11, 1), (16, 4), (17, 2), (20, 2)]) else (if i < 42 then [(5, 2), (6, 1), (8, 2), (9, 6), (10, 1), (11, 1), (16, 2), (17, 4), (20, 1), (21, 1)] else [(5, 3), (6, 1), (8, 5), (9, 3), (10, 1), (11, 2), (16, 5), (21, 2), (22, 1)])))) else (if i < 50 then (if i < 46 then (if i < 44 then [(8, 5), (9, 2), (10, 1), (11, 1), (15, 4), (20, 2), (22, 2)] else (if i < 45 then [(8, 5), (9, 5), (10, 3), (11, 1), (15, 9), (16, 4), (17, 4), (18, 2), (19, 1), (20, 3), (21, 1), (22, 2), (23, 1), (24, 1), (26, 1), (29, 3), (36, 1), (39, 1), (43, 1)] else [(8, 2), (9, 5), (10, 3), (11, 1), (15, 4), (16, 8), (17, 4), (18, 2), (20, 2), (21, 1), (22, 1), (23, 1), (25, 1), (27, 1), (29, 2), (30, 2), (39, 1), (40, 1)])) else (if i < 48 then (if i < 47 then [(5, 3), (6, 2), (8, 8), (9, 8), (10, 5), (11, 2), (12, 1), (13, 1), (15, 4), (16, 8), (17, 5), (18, 3), (20, 1), (21, 2), (22, 1), (23, 1), (25, 1), (27, 1), (30, 4), (41, 1), (42, 1)] else [(8, 2), (9, 4), (10, 3), (15, 4), (16, 4), (17, 5), (18, 2), (19, 1), (20, 1), (21, 1), (24, 1), (25, 1), (28, 1), (29, 2), (31, 2), (34, 1), (36, 1)]) else (if i < 49 then [(5, 2), (6, 2), (8, 4), (9, 8), (10, 5), (11, 1), (12, 1), (14, 1), (15, 2), (16, 7), (17, 6), (18, 3), (20, 1), (21, 1), (24, 1), (25, 1), (28, 1), (30, 2), (31, 3), (41, 1)] else [(4, 1), (5, 7), (6, 6), (7, 1), (8, 5), (9, 14), (10, 9), (11, 1), (12, 1), (14, 2), (16, 10), (17, 7), (18, 4), (21, 2), (25, 2), (28, 1), (31, 5), (38, 1)]))) else (if i < 54 then (if i < 52 then (if i < 51 then [(8, 1), (9, 2), (10, 3), (15, 3), (16, 3), (17, 5), (18, 2), (19, 1), (26, 1), (27, 1), (28, 1), (29, 2), (32, 2), (34, 1), (35, 1)] else [(5, 1), (6, 2), (8, 3), (9, 5), (10, 5), (13, 1), (14, 1), (15, 2), (16, 3), (17, 7), (18, 3), (19, 1), (26, 1), (27, 1), (28, 1), (30, 2), (32, 3), (37, 1)]) else (if i < 53 then [(4, 1), (5, 3), (6, 6), (7, 1), (8, 2), (9, 10), (10, 9), (13, 1), (14, 2), (16, 4), (17, 11), (18, 4), (27, 2), (28, 1), (31, 2), (32, 4)] else [(4, 5), (5, 6), (6, 15), (7, 1), (9, 18), (10, 15), (14, 3), (17, 18), (18, 5), (28, 3), (32, 6)])) else (if i < 56 then (if i < 55 then [(15, 1), (16, 2), (17, 3), (18, 4), (29, 2), (30, 2), (31, 2), (32, 2), (33, 1)] else [(8, 1), (9, 2), (10, 3), (15, 2), (16, 3), (17, 4), (18, 5), (29, 1), (30, 2), (31, 2), (32, 2), (33, 2)]) else (if i < 57 then [(5, 1), (6, 2), (8, 2), (9, 4), (10, 7), (15, 1), (16, 4), (17, 5), (18, 8), (30, 2), (31, 2), (32, 2), (33, 3)] else [(4, 1), (5, 2), (6, 7), (8, 1), (9, 6), (10, 15), (16, 3), (17, 6), (18, 13), (31, 3), (32, 2), (33, 4)])))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then [(4, 5), (5, 1), (6, 20), (9, 4), (10, 30), (17, 6), (18, 20), (32, 4), (33, 5)] else (if i < 60 then [(16, 2), (17, 3), (18, 6), (30, 2), (31, 1), (32, 3), (33, 1), (34, 1), (37, 1)] else [(17, 3), (18, 10), (31, 3), (32, 4), (33, 1), (35, 1)])) else (if i < 63 then (if i < 62 then [(18, 16), (32, 8), (33, 1)] else [(15, 2), (16, 2), (17, 4), (18, 1), (19, 1), (29, 2), (32, 2), (34, 1), (35, 1), (36, 1), (38, 1), (41, 1)]) else (if i < 64 then [(17, 4), (18, 6), (19, 1), (31, 4), (32, 2), (33, 1), (34, 2)] else [(9, 2), (10, 5), (16, 2), (17, 5), (18, 7), (19, 1), (31, 2), (32, 3), (33, 2), (34, 1), (37, 1)]))) else (if i < 68 then (if i < 66 then [(10, 9), (17, 6), (18, 11), (32, 6), (33, 2), (35, 1)] else (if i < 67 then [(4, 1), (5, 6), (6, 3), (9, 18), (10, 3), (11, 1), (17, 18), (18, 1), (21, 3), (32, 6), (38, 3)] else [(15, 2), (16, 3), (17, 3), (18, 1), (20, 1), (21, 1), (29, 2), (31, 2), (34, 1), (36, 1), (38, 1), (39, 1), (42, 1)])) else (if i < 70 then (if i < 69 then [(16, 2), (17, 5), (18, 1), (20, 1), (21, 1), (30, 2), (31, 2), (32, 1), (36, 1), (37, 1), (40, 1), (41, 1)] else [(8, 2), (9, 3), (10, 1), (15, 2), (16, 2), (17, 6), (18, 1), (19, 1), (20, 1), (21, 1), (30, 2), (32, 3), (36, 1), (37, 1), (38, 1), (41, 1)]) else (if i < 71 then [(6, 4), (9, 4), (10, 11), (17, 8), (18, 10), (19, 1), (32, 4), (33, 3), (37, 2)] else [(5, 2), (6, 1), (8, 2), (9, 8), (10, 2), (11, 1), (16, 4), (17, 10), (18, 1), (20, 1), (21, 2), (31, 2), (32, 4), (38, 1), (41, 2)])))) else (if i < 79 then (if i < 75 then (if i < 73 then [(5, 3), (6, 1), (8, 5), (9, 6), (10, 2), (11, 2), (16, 10), (17, 3), (18, 1), (21, 4), (22, 1), (31, 5), (38, 2), (42, 2)] else (if i < 74 then [(15, 2), (16, 5), (17, 2), (18, 1), (20, 1), (21, 1), (22, 1), (29, 2), (30, 2), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1)] else [(16, 4), (17, 3), (18, 1), (21, 2), (22, 1), (30, 4), (31, 1), (39, 2), (41, 2)])) else (if i < 77 then (if i < 76 then [(8, 2), (9, 3), (10, 1), (11, 1), (15, 2), (16, 5), (17, 3), (18, 1), (20, 1), (21, 2), (22, 1), (30, 2), (31, 3), (38, 1), (39, 1), (41, 1), (42, 1)] else [(9, 4), (10, 1), (11, 1), (16, 4), (17, 6), (18, 1), (20, 2), (21, 1), (31, 4), (32, 2), (40, 1), (41, 2)]) else (if i < 78 then [(8, 5), (9, 2), (10, 1), (11, 1), (15, 4), (16, 5), (17, 2), (18, 1), (20, 2), (21, 1), (22, 2), (30, 4), (41, 2), (42, 2), (43, 1)] else [(15, 7), (16, 2), (17, 2), (18, 1), (19, 1), (20, 2), (22, 1), (29, 3), (36, 2), (39, 2), (43, 2)]))) else (if i < 83 then (if i < 81 then (if i < 80 then [(15, 7), (16, 7), (17, 7), (18, 4), (19, 1), (20, 2), (21, 1), (22, 1), (29, 10), (30, 3), (31, 3), (32, 3), (33, 1), (34, 2), (35, 1), (36, 3), (38, 1), (39, 3), (40, 1), (41, 1), (42, 1), (43, 2), (44, 1), (45, 1), (47, 1), (50, 1), (54, 2), (62, 1), (67, 1), (73, 1), (78, 1)] else [(15, 2), (16, 7), (17, 7), (18, 4), (20, 1), (21, 2), (22, 1), (29, 4), (30, 9), (31, 4), (32, 3), (33, 1), (36, 1), (37, 1), (39, 2), (40, 1), (41, 3), (42, 1), (43, 1), (44, 1), (46, 1), (48, 1), (51, 1), (54, 2), (55, 1), (68, 1), (73, 1), (74, 1)]) else (if i < 82 then [(8, 5), (9, 5), (10, 3), (11, 1), (15, 9), (16, 9), (17, 9), (18, 5), (19, 1), (20, 3), (21, 2), (22, 2), (23, 1), (24, 1), (26, 1), (29, 3), (30, 9), (31, 4), (32, 4), (33, 2), (36, 1), (37, 1), (38, 1), (39, 1), (41, 3), (42, 2), (43, 1), (44, 1), (46, 1), (48, 1), (51, 1), (55, 3), (69, 1), (75, 1), (77, 1)] else [(15, 2), (16, 5), (17, 7), (18, 4), (20, 1), (21, 1), (29, 4), (30, 5), (31, 6), (32, 3), (33, 1), (34, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (45, 1), (46, 1), (49, 1), (52, 1), (54, 2), (56, 1), (59, 1), (67, 1), (68, 1)])) else (if i < 85 then (if i < 84 then [(8, 2), (9, 5), (10, 3), (11, 1), (15, 4), (16, 10), (17, 9), (18, 5), (20, 2), (21, 2), (22, 1), (23, 1), (25, 1), (27, 1), (29, 2), (30, 6), (31, 8), (32, 4), (33, 2), (38, 1), (39, 1), (40, 1), (41, 2), (42, 1), (45, 1), (46, 1), (49, 1), (52, 1), (55, 2), (56, 2), (75, 1), (76, 1)] else [(5, 3), (6, 2), (8, 8), (9, 11), (10, 7), (11, 2), (12, 1), (13, 1), (15, 4), (16, 16), (17, 13), (18, 8), (20, 1), (21, 4), (22, 1), (23, 1), (25, 2), (27, 2), (30, 8), (31, 8), (32, 5), (33, 3), (38, 2), (41, 2), (42, 2), (46, 2), (49, 1), (52, 1), (56, 4), (71, 1), (72, 1)]) else (if i < 86 then [(15, 2), (16, 3), (17, 6), (18, 4), (19, 1), (29, 4), (30, 3), (31, 5), (32, 4), (33, 1), (34, 2), (35, 1), (36, 1), (38, 1), (41, 1), (47, 1), (48, 1), (49, 1), (53, 1), (54, 2), (57, 1), (60, 1), (62, 1), (63, 1)] else [(8, 2), (9, 4), (10, 3), (15, 4), (16, 6), (17, 9), (18, 5), (19, 1), (20, 1), (21, 1), (24, 1), (25, 1), (28, 1), (29, 2), (30, 4), (31, 6), (32, 5), (33, 2), (34, 1), (36, 1), (37, 1), (38, 1), (41, 1), (47, 1), (48, 1), (49, 1), (53, 1), (55, 2), (57, 2), (64, 1), (69, 1)]))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then [(5, 2), (6, 2), (8, 4), (9, 10), (10, 7), (11, 1), (12, 1), (14, 1), (15, 2), (16, 11), (17, 14), (18, 8), (20, 1), (21, 2), (24, 1), (25, 2), (28, 2), (30, 4), (31, 10), (32, 6), (33, 3), (38, 1), (41, 2), (48, 2), (49, 1), (53, 1), (56, 2), (57, 3), (71, 1)] else (if i < 89 then [(4, 1), (5, 7), (6, 7), (7, 1), (8, 5), (9, 21), (10, 15), (11, 1), (12, 1), (14, 3), (16, 15), (17, 21), (18, 13), (21, 3), (25, 3), (28, 3), (31, 15), (32, 7), (33, 4), (38, 3), (49, 3), (53, 1), (57, 5), (66, 1)] else [(15, 1), (16, 2), (17, 3), (18, 4), (29, 3), (30, 3), (31, 3), (32, 6), (33, 1), (34, 1), (35, 1), (37, 1), (50, 1), (51, 1), (52, 1), (53, 1), (54, 2), (58, 1), (59, 1), (60, 1), (61, 1)])) else (if i < 92 then (if i < 91 then [(8, 1), (9, 2), (10, 3), (15, 3), (16, 4), (17, 7), (18, 5), (19, 1), (26, 1), (27, 1), (28, 1), (29, 2), (30, 3), (31, 3), (32, 7), (33, 2), (34, 1), (35, 1), (37, 1), (50, 1), (51, 1), (52, 1), (53, 1), (55, 2), (58, 2), (64, 1), (65, 1)] else [(5, 1), (6, 2), (8, 3), (9, 6), (10, 7), (13, 1), (14, 1), (15, 2), (16, 6), (17, 12), (18, 8), (19, 1), (26, 1), (27, 2), (28, 2), (30, 4), (31, 3), (32, 10), (33, 3), (37, 2), (51, 2), (52, 1), (53, 1), (56, 2), (58, 3), (70, 1)]) else (if i < 93 then [(4, 1), (5, 3), (6, 7), (7, 1), (8, 2), (9, 13), (10, 15), (13, 1), (14, 3), (16, 6), (17, 21), (18, 13), (27, 3), (28, 3), (31, 6), (32, 15), (33, 4), (52, 3), (53, 1), (57, 2), (58, 4)] else [(4, 5), (5, 6), (6, 20), (7, 1), (9, 24), (10, 30), (14, 4), (17, 36), (18, 20), (28, 6), (32, 24), (33, 5), (53, 4), (58, 6)]))) else (if i < 98 then (if i < 96 then (if i < 95 then [(29, 1), (30, 2), (31, 3), (32, 4), (33, 5), (54, 2), (55, 2), (56, 2), (57, 2), (58, 2)] else [(30, 2), (31, 3), (32, 4), (33, 7), (55, 2), (56, 1), (57, 1), (58, 3), (59, 1), (64, 1), (70, 1)]) else (if i < 97 then [(31, 3), (32, 4), (33, 11), (56, 3), (57, 1), (58, 4), (60, 1), (65, 1)] else [(32, 4), (33, 17), (57, 4), (58, 5), (61, 1)])) else (if i < 100 then (if i < 99 then [(33, 25), (58, 10)] else [(29, 2), (30, 2), (31, 2), (32, 5), (33, 1), (34, 1), (35, 1), (37, 1), (54, 2), (58, 1), (59, 1), (60, 1), (61, 1), (62, 1), (66, 1), (69, 1), (71, 1)]) else (if i < 101 then [(31, 2), (32, 5), (33, 7), (34, 1), (37, 1), (56, 2), (57, 3), (58, 2), (59, 1), (63, 1), (64, 1)] else [(32, 6), (33, 11), (35, 1), (57, 6), (58, 2), (60, 2)])))) else (if i < 109 then (if i < 105 then (if i < 103 then [(29, 2), (30, 2), (31, 4), (32, 3), (33, 1), (34, 1), (36, 1), (38, 1), (41, 1), (54, 2), (57, 1), (60, 1), (62, 1), (63, 1), (66, 1), (67, 1), (72, 1), (75, 1)] else (if i < 104 then [(30, 2), (31, 2), (32, 6), (33, 1), (36, 1), (37, 1), (38, 1), (41, 1), (55, 2), (57, 2), (62, 1), (64, 1), (65, 1), (68, 1), (71, 1), (76, 1)] else [(29, 2), (30, 3), (31, 5), (32, 2), (33, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (54, 2), (56, 1), (59, 1), (67, 1), (68, 1), (71, 1), (72, 1), (73, 1), (77, 1)])) else (if i < 107 then (if i < 106 then [(30, 2), (31, 5), (32, 3), (33, 1), (38, 2), (39, 1), (41, 1), (42, 1), (55, 2), (56, 2), (64, 1), (67, 1), (69, 1), (71, 1), (74, 1), (75, 1)] else [(31, 4), (32, 6), (33, 1), (38, 1), (40, 1), (41, 2), (56, 4), (68, 2), (69, 2), (70, 2)]) else (if i < 108 then [(29, 2), (30, 7), (31, 2), (32, 2), (33, 1), (36, 1), (37, 1), (39, 1), (41, 2), (42, 1), (43, 1), (54, 2), (55, 1), (68, 1), (69, 1), (73, 1), (74, 1), (75, 1), (77, 1), (78, 1)] else [(30, 4), (31, 5), (32, 2), (33, 1), (38, 1), (41, 2), (42, 2), (43, 1), (55, 4), (73, 2), (75, 2), (76, 2)]))) else (if i < 113 then (if i < 111 then (if i < 110 then [(29, 9), (30, 2), (31, 2), (32, 2), (33, 1), (34, 2), (35, 1), (36, 2), (39, 2), (40, 1), (43, 1), (54, 2), (62, 2), (67, 2), (73, 2), (78, 2)] else [(29, 9), (30, 9), (31, 9), (32, 9), (33, 5), (34, 2), (35, 1), (36, 2), (37, 1), (38, 1), (39, 2), (40, 1), (41, 2), (42, 1), (43, 1), (54, 11), (55, 2), (56, 2), (57, 2), (58, 2), (59, 2), (60, 2), (61, 1), (62, 3), (63, 1), (66, 1), (67, 3), (68, 2), (69, 1), (71, 1), (72, 1), (73, 3), (74, 1), (75, 1), (77, 1), (78, 2), (79, 1), (80, 1), (82, 1), (85, 1), (89, 1), (94, 1), (99, 1), (102, 1), (104, 1), (107, 1), (109, 1)]) else (if i < 112 then [(29, 2), (30, 9), (31, 9), (32, 9), (33, 5), (36, 1), (37, 1), (38, 2), (39, 1), (41, 3), (42, 2), (43, 1), (54, 4), (55, 10), (56, 3), (57, 3), (58, 2), (62, 1), (64, 2), (65, 1), (67, 1), (68, 1), (69, 2), (71, 1), (73, 2), (74, 1), (75, 3), (76, 2), (77, 1), (78, 1), (79, 1), (81, 1), (83, 1), (86, 1), (90, 1), (94, 2), (103, 1), (105, 1), (107, 1), (108, 1)] else [(29, 2), (30, 5), (31, 10), (32, 9), (33, 5), (38, 2), (39, 1), (40, 1), (41, 2), (42, 1), (54, 4), (55, 5), (56, 8), (57, 2), (58, 2), (59, 1), (64, 1), (67, 1), (68, 2), (69, 2), (70, 2), (71, 2), (72, 1), (73, 1), (74, 1), (75, 1), (77, 1), (80, 1), (81, 1), (84, 1), (87, 1), (91, 1), (94, 2), (95, 1), (104, 1), (105, 1), (106, 1)])) else (if i < 115 then (if i < 114 then [(29, 2), (30, 4), (31, 7), (32, 9), (33, 5), (34, 1), (36, 1), (37, 1), (38, 1), (41, 1), (54, 4), (55, 4), (56, 5), (57, 5), (58, 2), (59, 1), (60, 1), (62, 1), (63, 1), (64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (71, 1), (72, 1), (75, 1), (76, 1), (82, 1), (83, 1), (84, 1), (88, 1), (92, 1), (94, 2), (96, 1), (100, 1), (102, 1), (103, 1)] else [(29, 2), (30, 3), (31, 4), (32, 8), (33, 5), (34, 1), (35, 1), (37, 1), (54, 4), (55, 3), (56, 3), (57, 6), (58, 3), (59, 1), (60, 2), (61, 1), (62, 1), (63, 1), (64, 1), (66, 1), (69, 1), (71, 1), (85, 1), (86, 1), (87, 1), (88, 1), (93, 1), (94, 2), (97, 1), (99, 1), (100, 1), (101, 1)]) else (if i < 116 then [(29, 1), (30, 2), (31, 3), (32, 4), (33, 5), (54, 3), (55, 3), (56, 3), (57, 3), (58, 7), (59, 1), (60, 1), (61, 1), (64, 1), (65, 1), (70, 1), (89, 1), (90, 1), (91, 1), (92, 1), (93, 1), (94, 2), (95, 1), (96, 1), (97, 1), (98, 1)] else [(29, 9), (30, 16), (31, 21), (32, 24), (33, 15), (34, 2), (35, 1), (36, 2), (37, 2), (38, 3), (39, 2), (40, 1), (41, 4), (42, 2), (43, 1), (54, 20), (55, 18), (56, 16), (57, 14), (58, 12), (59, 4), (60, 4), (61, 2), (62, 4), (63, 2), (64, 4), (65, 2), (66, 2), (67, 4), (68, 4), (69, 4), (70, 2), (71, 4), (72, 2), (73, 4), (74, 2), (75, 4), (76, 2), (77, 2), (78, 2), (79, 2), (80, 2), (81, 2), (82, 2), (83, 2), (84, 2), (85, 2), (86, 2), (87, 2), (88, 2), (89, 2), (90, 2), (91, 2), (92, 2), (93, 2), (94, 11), (95, 2), (96, 2), (97, 2), (98, 1), (99, 2), (100, 2), (101, 1), (102, 2), (103, 2), (104, 2), (105, 2), (106, 1), (107, 2), (108, 1), (109, 1), (110, 2), (111, 2), (112, 2), (113, 2), (114, 2), (115, 2)])))))))

def qsucc (i : Q) : List (Q × ℕ) := qsuccValues i.val

def qaccept (i : Q) : ℕ := if i = 0 then 1 else 0

def qv0 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 1 else 0) else 0) else 0) else 0) else 0) else 0)

def qv1 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0 else 1) else (if i < 5 then 1 else (if i < 6 then 0 else 1))) else (if i < 10 then 0 else (if i < 12 then (if i < 11 then 1 else 0) else 0))) else (if i < 21 then (if i < 17 then 0 else (if i < 19 then (if i < 18 then 0 else 1) else 0)) else 0)) else (if i < 43 then (if i < 36 then (if i < 32 then 0 else (if i < 34 then (if i < 33 then 0 else 1) else 0)) else 0) else 0)) else 0)

def qv2 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 2)) else (if i < 5 then (if i < 4 then 6 else 14) else (if i < 6 then 5 else 30))) else (if i < 10 then (if i < 8 then 5 else (if i < 9 then 5 else 10)) else (if i < 12 then (if i < 11 then 62 else 1) else 5))) else (if i < 21 then (if i < 17 then (if i < 15 then 10 else (if i < 16 then 5 else 10)) else (if i < 19 then (if i < 18 then 20 else 126) else (if i < 20 then 7 else 1))) else (if i < 25 then (if i < 23 then (if i < 22 then 2 else 1) else 5) else (if i < 27 then (if i < 26 then 10 else 5) else (if i < 28 then 10 else 20))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then 5 else (if i < 31 then 10 else 20)) else (if i < 34 then (if i < 33 then 40 else 254) else (if i < 35 then 7 else 11))) else (if i < 39 then (if i < 37 then 1 else (if i < 38 then 14 else 4)) else (if i < 41 then 1 else 2))) else (if i < 50 then (if i < 46 then (if i < 44 then 1 else 5) else (if i < 48 then (if i < 47 then 10 else 5) else (if i < 49 then 10 else 20))) else (if i < 54 then (if i < 52 then (if i < 51 then 5 else 10) else (if i < 53 then 20 else 40)) else (if i < 56 then (if i < 55 then 5 else 10) else (if i < 57 then 20 else 40)))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then 80 else (if i < 60 then 7 else 11)) else (if i < 63 then (if i < 62 then 17 else 1) else (if i < 64 then 7 else 14))) else (if i < 68 then (if i < 66 then 22 else (if i < 67 then 8 else 1)) else (if i < 70 then (if i < 69 then 1 else 2) else (if i < 71 then 28 else 4)))) else (if i < 79 then (if i < 75 then (if i < 73 then 4 else 1) else (if i < 77 then 2 else (if i < 78 then 2 else 1))) else (if i < 83 then (if i < 81 then 5 else (if i < 82 then 10 else 5)) else (if i < 85 then (if i < 84 then 10 else 20) else (if i < 86 then 5 else 10))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 20 else (if i < 89 then 40 else 5)) else (if i < 92 then (if i < 91 then 10 else 20) else (if i < 93 then 40 else 80))) else (if i < 98 then (if i < 96 then (if i < 95 then 5 else 7) else (if i < 97 then 11 else 17)) else (if i < 100 then (if i < 99 then 25 else 1) else (if i < 101 then 7 else 11)))) else (if i < 109 then 1 else (if i < 113 then (if i < 111 then (if i < 110 then 1 else 5) else 5) else (if i < 115 then 5 else (if i < 116 then 5 else 15)))))))

def qv3 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then 0 else (if i < 5 then (if i < 4 then 6 else 36) else (if i < 6 then 70 else 150))) else (if i < 10 then (if i < 8 then 100 else (if i < 9 then 144 else 225)) else (if i < 12 then (if i < 11 then 540 else 44) else (if i < 13 then 200 else 204)))) else (if i < 21 then (if i < 17 then (if i < 15 then 315 else (if i < 16 then 281 else 447)) else (if i < 19 then (if i < 18 then 705 else 1806) else (if i < 20 then 346 else 91))) else (if i < 25 then (if i < 23 then (if i < 22 then 135 else 72) else (if i < 24 then 385 else 393)) else (if i < 27 then (if i < 26 then 615 else 398) else (if i < 28 then 627 else 975))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then 533 else (if i < 31 then 858 else 1371)) else (if i < 34 then (if i < 33 then 2175 else 5796) else (if i < 35 then 669 else 930))) else (if i < 39 then (if i < 37 then 182 else (if i < 38 then 1059 else 411)) else (if i < 41 then (if i < 40 then 147 else 185) else (if i < 42 then 276 else 219)))) else (if i < 50 then (if i < 46 then (if i < 44 then 132 else (if i < 45 then 726 else 741)) else (if i < 48 then (if i < 47 then 1170 else 751) else (if i < 49 then 1194 else 1875))) else (if i < 54 then (if i < 52 then (if i < 51 then 758 else 1209) else (if i < 53 then 1911 else 2985)) else (if i < 56 then (if i < 55 then 993 else 1614) else (if i < 57 then 2604 else 4173)))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then 6645 else (if i < 60 then 1271 else 1805)) else (if i < 63 then (if i < 62 then 2590 else 358) else (if i < 64 then 1271 else 2028))) else (if i < 68 then (if i < 66 then 2823 else (if i < 67 then 1245 else 294)) else (if i < 70 then (if i < 69 then 367 else 549) else (if i < 71 then 3219 else 834)))) else (if i < 79 then (if i < 75 then (if i < 73 then 663 else (if i < 74 then 267 else 297)) else (if i < 77 then (if i < 76 then 444 else 558) else (if i < 78 then 399 else 252))) else (if i < 83 then (if i < 81 then (if i < 80 then 1351 else 1379) else (if i < 82 then 2193 else 1397)) else (if i < 85 then (if i < 84 then 2238 else 3540) else (if i < 86 then 1411 else 2268))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 3612 else (if i < 89 then 5685 else 1420)) else (if i < 92 then (if i < 91 then 2289 else 3657) else (if i < 93 then 5793 else 9075))) else (if i < 98 then (if i < 96 then (if i < 95 then 1825 else 2387) else (if i < 97 then 3467 else 5055)) else (if i < 100 then (if i < 99 then 7150 else 696) else (if i < 101 then 2387 else 3467)))) else (if i < 109 then (if i < 105 then (if i < 103 then 582 else (if i < 104 then 719 else 534)) else (if i < 107 then (if i < 106 then 591 else 725) else (if i < 108 then 507 else 537))) else (if i < 113 then (if i < 111 then (if i < 110 then 488 else 2486) else (if i < 112 then 2541 else 2573)) else (if i < 115 then (if i < 114 then 2597 else 2615) else (if i < 116 then 2624 else 8778)))))))

def qv4 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then 0 else (if i < 5 then (if i < 4 then 0 else 24) else (if i < 6 then 180 else 240))) else (if i < 10 then (if i < 8 then 600 else (if i < 9 then 776 else 1000)) else (if i < 12 then (if i < 11 then 1560 else 456) else (if i < 13 then 1990 else 2134)))) else (if i < 21 then (if i < 17 then (if i < 15 then 2800 else (if i < 16 then 2728 else 3680)) else (if i < 19 then (if i < 18 then 4900 else 8400) else (if i < 20 then 3120 else 1522))) else (if i < 25 then (if i < 23 then (if i < 22 then 2000 else 1168) else (if i < 24 then 6186 else 6539)) else (if i < 27 then (if i < 26 then 8760 else 6864) else (if i < 28 then 9352 else 12460))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then 8692 else (if i < 31 then 12036 else 16508)) else (if i < 34 then (if i < 33 then 22420 else 40824) else (if i < 35 then 10117 else 12702))) else (if i < 39 then (if i < 37 then 4752 else (if i < 38 then 13864 else 8540)) else (if i < 41 then (if i < 40 then 3748 else 4864) else (if i < 42 then 6452 else 4960)))) else (if i < 50 then (if i < 46 then (if i < 44 then 3204 else (if i < 45 then 18392 else 19339)) else (if i < 48 then (if i < 47 then 26284 else 20071) else (if i < 49 then 27728 else 37500))) else (if i < 54 then (if i < 52 then (if i < 51 then 20896 else 29048) else (if i < 53 then 39916 else 53740)) else (if i < 56 then (if i < 55 then 26184 else 36900) else (if i < 57 then 51576 else 71516)))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then 98380 else (if i < 60 then 30981 else 39714)) else (if i < 63 then (if i < 62 then 52092 else 14312) else (if i < 64 then 30970 else 43144))) else (if i < 68 then (if i < 66 then 54528 else (if i < 67 then 35804 else 11486)) else (if i < 70 then (if i < 69 then 14786 else 19736) else (if i < 71 then 59692 else 26912)))) else (if i < 79 then (if i < 75 then (if i < 73 then 20716 else (if i < 74 then 10052 else 11700)) else (if i < 77 then (if i < 76 then 15580 else 20196) else (if i < 78 then 13344 else 9198))) else (if i < 83 then (if i < 81 then (if i < 80 then 53071 else 55671) else (if i < 82 then 76472 else 57518)) else (if i < 85 then (if i < 84 then 80320 else 109816) else (if i < 86 then 59295 else 83288))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 115688 else (if i < 89 then 157500 else 61464)) else (if i < 92 then (if i < 91 then 86616 else 121028) else (if i < 93 then 167308 else 226900))) else (if i < 98 then (if i < 96 then (if i < 95 then 76100 else 91559) else (if i < 97 then 119762 else 159739)) else (if i < 100 then (if i < 99 then 211350 else 42136) else (if i < 101 then 91504 else 119674)))) else (if i < 109 then (if i < 105 then (if i < 103 then 34364 else (if i < 104 then 43774 else 30564)) else (if i < 107 then (if i < 106 then 35238 else 44164) else (if i < 108 then 28426 else 30960))) else (if i < 113 then (if i < 111 then (if i < 110 then 26972 else 149921) else (if i < 112 then 157126 else 161925)) else (if i < 115 then (if i < 114 then 166269 else 170823) else (if i < 116 then 176388 else 674612)))))))

def qv5 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then 0 else (if i < 5 then 0 else 120)) else (if i < 10 then (if i < 8 then 1200 else (if i < 9 then 1344 else 1500)) else (if i < 12 then (if i < 11 then 1800 else 1104) else (if i < 13 then 7180 else 7676)))) else (if i < 21 then (if i < 17 then (if i < 15 then 9000 else (if i < 16 then 8892 else 10600)) else (if i < 19 then (if i < 18 then 12500 else 16800) else (if i < 20 then 9640 else 6608))) else (if i < 25 then (if i < 23 then (if i < 22 then 7800 else 5572) else (if i < 24 then 35546 else 37888)) else (if i < 27 then (if i < 26 then 45850 else 39878) else (if i < 28 then 49050 else 59000))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then 46872 else (if i < 31 then 58100 else 71400)) else (if i < 34 then (if i < 33 then 87000 else 126000) else (if i < 35 then 51780 else 60240))) else (if i < 39 then (if i < 37 then 32910 else (if i < 38 then 63800 else 49000)) else (if i < 41 then (if i < 40 then 27754 else 33580) else (if i < 42 then 40650 else 33700)))) else (if i < 50 then (if i < 46 then (if i < 44 then 24188 else (if i < 45 then 159079 else 169018)) else (if i < 48 then (if i < 47 then 208660 else 176834) else (if i < 49 then 222135 else 273050))) else (if i < 54 then (if i < 52 then (if i < 51 then 184819 else 233710) else (if i < 53 then 292010 else 357300)) else (if i < 56 then (if i < 55 then 218524 else 277820) else (if i < 57 then 350680 else 439540)))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then 547100 else (if i < 60 then 245105 else 291430)) else (if i < 63 then (if i < 62 then 354584 else 148723) else (if i < 64 then 245050 else 309485))) else (if i < 68 then (if i < 66 then 364710 else (if i < 67 then 287700 else 125635)) else (if i < 70 then (if i < 69 then 153222 else 188310) else (if i < 71 then 388320 else 235510)))) else (if i < 79 then (if i < 75 then (if i < 73 then 193300 else (if i < 74 then 111430 else 128040)) else (if i < 77 then (if i < 76 then 157510 else 192220) else (if i < 78 then 136960 else 101472))) else (if i < 83 then (if i < 81 then (if i < 80 then 668498 else 708768) else (if i < 82 then 887355 else 738891)) else (if i < 85 then (if i < 84 then 941785 else 1174720) else (if i < 86 then 767135 else 984525))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 1249315 else (if i < 89 then 1552750 else 799258)) else (if i < 92 then (if i < 91 then 1028575 else 1313790) else (if i < 93 then 1659630 else 2055200))) else (if i < 98 then (if i < 96 then (if i < 95 then 945200 else 1074893) else (if i < 97 then 1302274 else 1613744)) else (if i < 100 then (if i < 99 then 2004400 else 634378) else (if i < 101 then 1074420 else 1301570)))) else (if i < 109 then (if i < 105 then (if i < 103 then 537899 else (if i < 104 then 656750 else 482481)) else (if i < 107 then (if i < 106 then 552446 else 662416) else (if i < 108 then 447412 else 490172))) else (if i < 113 then (if i < 111 then (if i < 110 then 421448 else 2693407) else (if i < 112 then 2851503 else 2965391)) else (if i < 115 then (if i < 114 then 3068460 else 3175390) else (if i < 116 then 3301353 else 15246330)))))))

def qv6 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then 0 else (if i < 10 then 720 else (if i < 12 then 720 else (if i < 13 then 10344 else 10728)))) else (if i < 21 then (if i < 17 then (if i < 15 then 11520 else (if i < 16 then 11448 else 12384)) else (if i < 19 then (if i < 18 then 13320 else 15120) else (if i < 20 then 11880 else 10152))) else (if i < 25 then (if i < 23 then (if i < 22 then 10944 else 9408) else (if i < 24 then 89064 else 93732)) else (if i < 27 then (if i < 26 then 105144 else 97392) else (if i < 28 then 110424 else 123120))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then 107328 else (if i < 31 then 122040 else 137904)) else (if i < 34 then (if i < 33 then 154920 else 191520) else (if i < 35 then 113940 else 124800))) else (if i < 39 then (if i < 37 then 88320 else (if i < 38 then 129120 else 112464)) else (if i < 41 then (if i < 40 then 79656 else 89520) else (if i < 42 then 100560 else 89880)))) else (if i < 50 then (if i < 46 then (if i < 44 then 72552 else (if i < 45 then 613940 else 648972)) else (if i < 48 then (if i < 47 then 747660 else 676176) else (if i < 49 then 789720 else 905964))) else (if i < 54 then (if i < 52 then (if i < 51 then 701652 else 823620) else (if i < 53 then 956844 else 1092720)) else (if i < 56 then (if i < 55 then 787536 else 925200) else (if i < 57 then 1080840 else 1255824)))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then 1451520 else (if i < 60 then 849680 else 953940)) else (if i < 63 then (if i < 62 then 1090800 else 617748) else (if i < 64 then 849600 else 994320))) else (if i < 68 then (if i < 66 then 1110240 else (if i < 67 then 968784 else 549980)) else (if i < 70 then (if i < 69 then 631848 else 727380) else (if i < 71 then 1157520 else 847260)))) else (if i < 79 then (if i < 75 then (if i < 73 then 741480 else (if i < 74 then 502380 else 558480)) else (if i < 77 then (if i < 76 then 644460 else 738600) else (if i < 78 then 580440 else 463992))) else (if i < 83 then (if i < 81 then (if i < 80 then 3736748 else 3954232) else (if i < 82 then 4638114 else 4120882)) else (if i < 85 then (if i < 84 then 4907940 else 5737920) else (if i < 86 then 4271682 else 5118060))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 6071130 else (if i < 89 then 7074084 else 4430834)) else (if i < 92 then (if i < 91 then 5318826 else 6343980) else (if i < 93 then 7493124 else 8700120))) else (if i < 98 then (if i < 96 then (if i < 95 then 5022600 else 5490470) else (if i < 97 then 6284320 else 7338244)) else (if i < 100 then (if i < 99 then 8621000 else 3825074) else (if i < 101 then 5489200 else 6282540)))) else (if i < 109 then (if i < 105 then (if i < 103 then 3382820 else (if i < 104 then 3931950 else 3098618)) else (if i < 107 then (if i < 106 then 3461794 else 3959904) else (if i < 108 then 2898708 else 3144888))) else (if i < 113 then (if i < 111 then (if i < 110 then 2735312 else 21023242) else (if i < 112 then 22243012 else 23162267)) else (if i < 115 then (if i < 114 then 23986879 else 24814364) else (if i < 116 then 25740462 else 149229374)))))))

def qv7 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then 0 else (if i < 10 then 0 else (if i < 12 then 0 else 5040))) else (if i < 21 then 5040 else (if i < 25 then (if i < 23 then 5040 else (if i < 24 then 99384 else 102144)) else (if i < 27 then (if i < 26 then 107688 else 104184) else (if i < 28 then 110376 else 115920))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then 108864 else (if i < 31 then 115416 else 121968)) else (if i < 34 then (if i < 33 then 128520 else 141120) else (if i < 35 then 111888 else 116640))) else (if i < 39 then (if i < 37 then 100152 else (if i < 38 then 118440 else 111888)) else (if i < 41 then (if i < 40 then 95592 else 100800) else (if i < 42 then 106344 else 101136)))) else (if i < 50 then (if i < 46 then (if i < 44 then 91392 else (if i < 45 then 1160964 else 1209504)) else (if i < 48 then (if i < 47 then 1319136 else 1246344) else (if i < 49 then 1371132 else 1489824))) else (if i < 54 then (if i < 52 then (if i < 51 then 1278708 else 1411032) else (if i < 53 then 1545600 else 1673280)) else (if i < 56 then (if i < 55 then 1372560 else 1513344) else (if i < 57 then 1662192 else 1819104)))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then 1984080 else (if i < 60 then 1436772 else 1540872)) else (if i < 63 then (if i < 62 then 1672800 else 1192524) else (if i < 64 then 1436736 else 1580796))) else (if i < 68 then (if i < 66 then 1690080 else (if i < 67 then 1570464 else 1110948)) else (if i < 70 then (if i < 69 then 1209912 else 1319304) else (if i < 71 then 1732920 else 1448328)))) else (if i < 79 then (if i < 75 then (if i < 73 then 1337112 else (if i < 74 then 1047984 else 1122408)) else (if i < 77 then (if i < 76 then 1226736 else 1332240) else (if i < 78 then 1147608 else 991296))) else (if i < 83 then (if i < 81 then (if i < 80 then 10626520 else 11138624) else (if i < 82 then 12424328 else 11533168)) else (if i < 85 then (if i < 84 then 13009332 else 14467572) else (if i < 86 then 11879268 else 13457640))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 15125964 else (if i < 89 then 16770516 else 12223220)) else (if i < 92 then (if i < 91 then 13862520 else 15642564) else (if i < 93 then 17517108 else 19362000))) else (if i < 98 then (if i < 96 then (if i < 95 then 13344240 else 14161256) else (if i < 97 then 15508716 else 17247216)) else (if i < 100 then (if i < 99 then 19303200 else 11150708) else (if i < 101 then 14159900 else 15506904)))) else (if i < 109 then (if i < 105 then (if i < 103 then 10238804 else (if i < 104 then 11373456 else 9602716)) else (if i < 107 then (if i < 106 then 10418864 else 11432616) else (if i < 108 then 9116004 else 9716616))) else (if i < 113 then (if i < 111 then (if i < 110 then 8681176 else 84425718) else (if i < 112 then 88718180 else 92029030)) else (if i < 115 then (if i < 114 then 94967112 else 97823766) else (if i < 116 then 100873858 else 761097628)))))))

def qv8 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then (if i < 14 then 0 else (if i < 21 then 0 else (if i < 25 then (if i < 23 then 0 else 40320) else 40320))) else (if i < 43 then 40320 else (if i < 50 then (if i < 46 then (if i < 44 then 40320 else (if i < 45 then 1050480 else 1073280)) else (if i < 48 then (if i < 47 then 1117632 else 1090176) else (if i < 49 then 1139712 else 1184064))) else (if i < 54 then (if i < 52 then (if i < 51 then 1104336 else 1156032) else (if i < 53 then 1205568 else 1249920)) else (if i < 56 then (if i < 55 then 1141056 else 1193472) else (if i < 57 then 1245888 else 1298304)))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then 1350720 else (if i < 60 then 1165248 else 1203264)) else (if i < 63 then (if i < 62 then 1249920 else 1072080) else (if i < 64 then 1165248 else 1217664))) else (if i < 68 then (if i < 66 then 1255680 else (if i < 67 then 1217664 else 1037760)) else (if i < 70 then (if i < 69 then 1079424 else 1123776) else (if i < 71 then 1270080 else 1173312)))) else (if i < 79 then (if i < 75 then (if i < 73 then 1131648 else (if i < 74 then 1009344 else 1042944)) else (if i < 77 then (if i < 76 then 1087296 else 1128960) else (if i < 78 then 1053696 else 981504))) else (if i < 83 then (if i < 81 then (if i < 80 then 15992664 else 16532880) else (if i < 82 then 17691552 else 16947072)) else (if i < 85 then (if i < 84 then 18262272 else 19494144) else (if i < 86 then 17301120 else 18692160))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 20086752 else (if i < 89 then 21391104 else 17636616)) else (if i < 92 then (if i < 91 then 19064352 else 20536512) else (if i < 93 then 22009344 else 23385600))) else (if i < 98 then (if i < 96 then (if i < 95 then 18627840 else 19309368) else (if i < 97 then 20405256 else 21782736)) else (if i < 100 then (if i < 99 then 23368800 else 16733448) else (if i < 101 then 19308864 else 20404608)))) else (if i < 109 then (if i < 105 then (if i < 103 then 15873000 else (if i < 104 then 16942608 else 15233712)) else (if i < 107 then (if i < 106 then 16053792 else 16998528) else (if i < 108 then 14710848 else 15355200))) else (if i < 113 then (if i < 111 then (if i < 110 then 14207424 else 187730376) else (if i < 112 then 195250568 else 201105900)) else (if i < 115 then (if i < 114 then 206242988 else 211104352) else (if i < 116 then 216085960 else 2216938688)))))))

def qv9 (i : ℕ) : ℕ := (if i < 58 then (if i < 29 then 0 else (if i < 43 then 0 else (if i < 50 then (if i < 46 then (if i < 44 then 0 else 362880) else 362880) else 362880))) else (if i < 87 then (if i < 72 then 362880 else (if i < 79 then 362880 else (if i < 83 then (if i < 81 then (if i < 80 then 12112272 else 12321072) else (if i < 82 then 12720240 else 12479616)) else (if i < 85 then (if i < 84 then 12925440 else 13324608) else (if i < 86 then 12612240 else 13077504))))) else (if i < 102 then (if i < 94 then (if i < 90 then (if i < 88 then 13523328 else (if i < 89 then 13922496 else 12733200)) else (if i < 92 then (if i < 91 then 13204944 else 13670208) else (if i < 93 then 14116032 else 14515200))) else (if i < 98 then (if i < 96 then (if i < 95 then 13063680 else 13281408) else (if i < 97 then 13623552 else 14043456)) else (if i < 100 then (if i < 99 then 14515200 else 12442896) else (if i < 101 then 13281408 else 13623552)))) else (if i < 109 then (if i < 105 then (if i < 103 then 12140496 else (if i < 104 then 12515472 else 11904192)) else (if i < 107 then (if i < 106 then 12206592 else 12534912) else (if i < 108 then 11700288 else 11950848))) else (if i < 113 then (if i < 111 then (if i < 110 then 11491488 else 233204544) else (if i < 112 then 239586264 else 244560600)) else (if i < 115 then (if i < 114 then 248875344 else 252865800) else (if i < 116 then 256812120 else 3823564320)))))))

def qv10 (i : ℕ) : ℕ := (if i < 58 then 0 else (if i < 87 then (if i < 72 then 0 else (if i < 79 then 0 else 3628800)) else (if i < 102 then 3628800 else (if i < 109 then 3628800 else (if i < 113 then (if i < 111 then (if i < 110 then 3628800 else 151331040) else (if i < 112 then 153419040 else 155040480)) else (if i < 115 then (if i < 114 then 156431520 else 157692960) else (if i < 116 then 158902560 else 3859225344)))))))

def qv11 (i : ℕ) : ℕ := (if i < 58 then 0 else (if i < 87 then 0 else (if i < 102 then 0 else (if i < 109 then 0 else (if i < 113 then (if i < 111 then (if i < 110 then 0 else 39916800) else 39916800) else (if i < 115 then 39916800 else (if i < 116 then 39916800 else 2105136000)))))))

def qv12 (i : ℕ) : ℕ := (if i < 58 then 0 else (if i < 87 then 0 else (if i < 102 then 0 else (if i < 109 then 0 else (if i < 113 then 0 else (if i < 115 then 0 else (if i < 116 then 0 else 479001600)))))))

def qvec (k : ℕ) (i : Q) : ℕ :=
  match k with
  | 0 => qv0 i.val
  | 1 => qv1 i.val
  | 2 => qv2 i.val
  | 3 => qv3 i.val
  | 4 => qv4 i.val
  | 5 => qv5 i.val
  | 6 => qv6 i.val
  | 7 => qv7 i.val
  | 8 => qv8 i.val
  | 9 => qv9 i.val
  | 10 => qv10 i.val
  | 11 => qv11 i.val
  | 12 => qv12 i.val
  | _ => 0

def qtargets (q : Q) : List Q :=
  (qsucc q).flatMap fun e => List.replicate e.2 e.1

def signature (S : State) : List Q :=
  forcedKernelSort (maskStrictTargets classCode S)

end A249967Proof

end

/- Count. -/
section

namespace A249967Count
open Finset
variable {S : Type*}

def weightedSum (es : List (S × ℕ)) (f : S → ℕ) : ℕ :=
  (es.map fun e => e.2 * f e.1).sum

def loopPaths (next : S → List (S × ℕ)) (accept : S → ℕ) : ℕ → S → ℕ
  | 0, s => accept s
  | n + 1, s => loopPaths next accept n s + weightedSum (next s) (loopPaths next accept n)

lemma weightedSum_mul (es : List (S × ℕ)) (f : S → ℕ) (c : ℕ) :
    weightedSum es (fun s => f s * c) = weightedSum es f * c := by
  induction es with
  | nil => simp [weightedSum]
  | cons e es ih =>
    simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

lemma weightedSum_sum {I : Type*} (es : List (S × ℕ)) (s : Finset I)
    (f : I → S → ℕ) :
    weightedSum es (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, weightedSum es (f i) := by
  induction es with
  | nil => simp [weightedSum]
  | cons e es ih =>
    simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_sum, ih, sum_add_distrib]

lemma binomial_step (v : ℕ → ℕ) (hv : v 13 = 0) (m : ℕ) :
    (∑ k ∈ range 13, v k * m.choose k) +
      (∑ k ∈ range 13, v (k + 1) * m.choose k) =
      ∑ k ∈ range 13, v k * (m + 1).choose k := by
  have hA := sum_range_succ' (fun k => v k * m.choose k) 12
  have hB := sum_range_succ (fun k => v (k + 1) * m.choose k) 12
  have hC := sum_range_succ' (fun k => v k * (m + 1).choose k) 12
  rw [hA, hB, hC, hv]
  simp only [Nat.choose_zero_right, mul_one, zero_mul, add_zero,
    Nat.choose_succ_succ', mul_add, sum_add_distrib]
  omega

/-- A loop at each state gives the binomial transform of the strict-transition vectors. -/
theorem loopPaths_binomial (next : S → List (S × ℕ)) (accept : S → ℕ)
    (v : ℕ → S → ℕ)
    (hv0 : ∀ s, v 0 s = accept s)
    (hvstep : ∀ k < 13, ∀ s, weightedSum (next s) (v k) = v (k + 1) s)
    (hvstop : ∀ s, v 13 s = 0) :
    ∀ m s, loopPaths next accept m s = ∑ k ∈ range 13, v k s * m.choose k := by
  intro m
  induction m with
  | zero =>
    intro s
    rw [sum_range_succ' (fun k => v k s * Nat.choose 0 k) 12]
    simp [loopPaths, hv0]
  | succ m ih =>
    intro s
    have ht : weightedSum (next s) (loopPaths next accept m) =
        ∑ k ∈ range 13, v (k + 1) s * m.choose k := by
      rw [show loopPaths next accept m =
        (fun t => ∑ k ∈ range 13, v k t * m.choose k) from funext ih]
      rw [weightedSum_sum]
      apply sum_congr rfl
      intro k hk
      rw [weightedSum_mul, hvstep k (mem_range.mp hk) s]
    rw [loopPaths, ih, ht]
    exact binomial_step (fun k => v k s) (hvstop s) m

end A249967Count

end

/- Lumping. -/
section

namespace A249967Proof

open scoped BigOperators

theorem sum_step (f : State → ℕ) (S : State) :
    (∑ T : State, if Step S T then f T else 0) = f S + ∑ T ∈ strictNext S, f T := by
  classical
  have hfilter : Finset.univ.filter (fun T : State => T ≠ S ∧ Step S T) = strictNext S := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_strictNext]
  calc
    _ = ∑ T : State, ((if T = S then f S else 0) +
        (if T ≠ S ∧ Step S T then f T else 0)) := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases he : T = S
      · subst T
        simp [step_refl]
      · by_cases hh : Step S T <;> simp [he, hh]
    _ = f S + ∑ T ∈ strictNext S, f T := by
      rw [Finset.sum_add_distrib, ← hfilter, Finset.sum_filter]
      simp

theorem statePaths_succ_strict (m : ℕ) (S : State) :
    statePaths (m + 1) S = statePaths m S + ∑ T ∈ strictNext S, statePaths m T :=
  sum_step _ _

theorem sum_expanded {Q : Type*} (es : List (Q × ℕ)) (f : Q → ℕ) :
    (((es.flatMap fun e => List.replicate e.2 e.1 : List Q) : Multiset Q).map f).sum =
      A249967Count.weightedSum es f := by
  induction es with
  | nil => simp [A249967Count.weightedSum]
  | cons e es ih =>
    simp only [List.flatMap_cons, ← Multiset.coe_add, Multiset.map_add, Multiset.sum_add]
    rw [ih]
    simp [A249967Count.weightedSum, Nat.mul_comm]

theorem sum_strict_class {Q : Type*} (κ : State → Q) (next : Q → List (Q × ℕ))
    (hs : ∀ S, (strictNext S).val.map κ =
      ((next (κ S)).flatMap (fun e => List.replicate e.2 e.1) : Multiset Q))
    (f : Q → ℕ) (S : State) :
    (∑ T ∈ strictNext S, f (κ T)) = A249967Count.weightedSum (next (κ S)) f := by
  rw [Finset.sum_eq_multiset_sum]
  change ((strictNext S).val.map (f ∘ κ)).sum = _
  rw [← Multiset.map_map]
  rw [hs S]
  exact sum_expanded _ _

theorem statePaths_eq_loopPaths {Q : Type*}
    (κ : State → Q) (next : Q → List (Q × ℕ)) (accept : Q → ℕ)
    (hacc : ∀ S, (if S = Finset.univ then 1 else 0) = accept (κ S))
    (hs : ∀ S, (strictNext S).val.map κ =
      ((next (κ S)).flatMap (fun e => List.replicate e.2 e.1) : Multiset Q)) :
    ∀ m S, statePaths m S = A249967Count.loopPaths next accept m (κ S) := by
  intro m
  induction m with
  | zero => intro S; exact hacc S
  | succ m ih =>
    intro S
    rw [statePaths_succ_strict, A249967Count.loopPaths, ih]
    congr 1
    simp only [ih]
    exact sum_strict_class κ next hs _ S

end A249967Proof

end

/- Numeric. -/
section

namespace A249967Proof

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem qvec_zero : ∀ i : Q, qvec 0 i = qaccept i := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem qvec_succ : ∀ k : Fin 13, ∀ i : Q,
    qvec (k.val + 1) i = ((qsucc i).map fun e => e.2 * qvec k.val e.1).sum := by
  decide +kernel

theorem qvec_thirteen (i : Q) : qvec 13 i = 0 := rfl

theorem class_empty : classOf ∅ = 116 := by decide +kernel

end A249967Proof

end

/- Formula. -/
section

namespace A249967Formula
open PowerSeries Finset
private def chooseSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1).choose k : ℚ)
private theorem chooseSeries_eq (k : ℕ) (hk : 0 < k) :
    chooseSeries k =
      (PowerSeries.mk fun n => ((k + n).choose k : ℚ)) * X ^ (k - 1) := by
  ext n
  rw [coeff_mul_X_pow']
  simp only [chooseSeries, coeff_mk]
  by_cases h : k - 1 ≤ n
  · rw [if_pos h]
    congr 2
    omega
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]
    simp
private theorem chooseSeries_mul (k : ℕ) (hk : 0 < k) (hk' : k ≤ 12) :
    chooseSeries k * (1 - X) ^ 13 = X ^ (k - 1) * (1 - X) ^ (12 - k) := by
  rw [chooseSeries_eq k hk]
  have hp : (1 - X : PowerSeries ℚ) ^ 13 =
      (1 - X) ^ (k + 1) * (1 - X) ^ (12 - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  calc
    _ = ((PowerSeries.mk fun n => ((k + n).choose k : ℚ)) * (1 - X) ^ (k + 1)) *
        X ^ (k - 1) * (1 - X) ^ (12 - k) := by ring
    _ = _ := by rw [PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one]; ring

noncomputable def numerator (c : ℕ → ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range 13, C (c k : ℚ) * X ^ (k - 1) * (1 - X) ^ (12 - k)

theorem gf_of_binomial (a c : ℕ → ℕ) (h0 : c 0 = 0) (h1 : c 1 = 0)
    (ha : ∀ n, a n = ∑ k ∈ range 13, c k * (n + 1).choose k) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 13 = numerator c := by
  have ha0 : a 0 = 0 := by
    rw [ha]
    norm_num [sum_range_succ, h0, h1, Nat.choose]
  have hg : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      ∑ k ∈ range 13, C (c k : ℚ) * chooseSeries k := by
    ext n
    simp only [map_sum, coeff_C_mul, chooseSeries, coeff_mk]
    by_cases hn : n = 0
    · subst n
      simp only [ite_true]
      rw [ha 0] at ha0
      exact_mod_cast ha0.symm
    · rw [if_neg hn, ha n]
      push_cast
      rfl
  rw [hg, sum_mul]
  unfold numerator
  apply sum_congr rfl
  intro k hk
  by_cases hz : k = 0
  · subst k
    simp [h0]
  · have hkpos : 0 < k := by omega
    have hkle : k ≤ 12 := by have := mem_range.mp hk; omega
    calc
      (C (c k : ℚ) * chooseSeries k) * (1 - X) ^ 13 =
          C (c k : ℚ) * (chooseSeries k * (1 - X) ^ 13) := by ring
      _ = _ := by rw [chooseSeries_mul k hkpos hkle]; ring

def strictCounts : ℕ → ℕ
  | 2 => 15
  | 3 => 8778
  | 4 => 674612
  | 5 => 15246330
  | 6 => 149229374
  | 7 => 761097628
  | 8 => 2216938688
  | 9 => 3823564320
  | 10 => 3859225344
  | 11 => 2105136000
  | 12 => 479001600
  | _ => 0

noncomputable def targetNumerator : PowerSeries ℚ :=
  X * (15 + 8628 * X + 596285 * X ^ 2 + 10163642 * X ^ 3 + 60659998 * X ^ 4
    + 149218290 * X ^ 5 + 162389570 * X ^ 6 + 78777198 * X ^ 7 + 16029715 * X ^ 8
    + 1141682 * X ^ 9 + 16577 * X ^ 10)

theorem numerator_eq : numerator strictCounts = targetNumerator := by
  norm_num [numerator, strictCounts, sum_range_succ, targetNumerator]
  ring

theorem recurrence_of_gf (a : ℕ → ℕ)
    (hgf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 13 = targetNumerator) (n : ℕ) (hn : 13 < n) :
    (a n : ℤ) = 13 * a (n - 1) - 78 * a (n - 2) + 286 * a (n - 3) - 715 * a (n - 4)
      + 1287 * a (n - 5) - 1716 * a (n - 6) + 1716 * a (n - 7) - 1287 * a (n - 8)
      + 715 * a (n - 9) - 286 * a (n - 10) + 78 * a (n - 11) - 13 * a (n - 12)
      + a (n - 13) := by
  let g : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)
  have hl : g * (1 - X) ^ 13 =
      g * X ^ 0 - 13 • (g * X ^ 1) + 78 • (g * X ^ 2) - 286 • (g * X ^ 3)
      + 715 • (g * X ^ 4) - 1287 • (g * X ^ 5) + 1716 • (g * X ^ 6)
      - 1716 • (g * X ^ 7) + 1287 • (g * X ^ 8) - 715 • (g * X ^ 9)
      + 286 • (g * X ^ 10) - 78 • (g * X ^ 11) + 13 • (g * X ^ 12) - g * X ^ 13 := by
    simp only [nsmul_eq_mul]
    ring
  have hr : targetNumerator =
      15 • (X : PowerSeries ℚ) ^ 1 + 8628 • X ^ 2 + 596285 • X ^ 3
      + 10163642 • X ^ 4 + 60659998 • X ^ 5 + 149218290 • X ^ 6
      + 162389570 • X ^ 7 + 78777198 • X ^ 8 + 16029715 • X ^ 9
      + 1141682 • X ^ 10 + 16577 • X ^ 11 := by
    simp only [targetNumerator, nsmul_eq_mul]
    ring
  have hc (k : ℕ) (hk : k < n) : coeff n (g * X ^ k) = (a (n - k) : ℚ) := by
    rw [coeff_mul_X_pow', if_pos (by omega)]
    simp only [g, coeff_mk]
    rw [if_neg (by omega)]
  have hx (k : ℕ) (hk : k < n) : coeff n (X ^ k : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  change g * (1 - X) ^ 13 = _ at hgf
  rw [hl, hr] at hgf
  have h := congrArg (coeff n) hgf
  simp only [map_add, map_sub, map_nsmul] at h
  simp (disch := omega) only [hc, hx, nsmul_eq_mul, mul_zero, add_zero, Nat.sub_zero] at h
  norm_num only [Nat.cast_ofNat] at h
  have hq : (a n : ℚ) = 13 * a (n - 1) - 78 * a (n - 2) + 286 * a (n - 3)
      - 715 * a (n - 4) + 1287 * a (n - 5) - 1716 * a (n - 6) + 1716 * a (n - 7)
      - 1287 * a (n - 8) + 715 * a (n - 9) - 286 * a (n - 10) + 78 * a (n - 11)
      - 13 * a (n - 12) + a (n - 13) := by linarith
  exact_mod_cast hq

theorem of_counts (a : ℕ → ℕ)
    (ha : ∀ n, a n = ∑ k ∈ range 13, strictCounts k * (n + 1).choose k) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 13 = targetNumerator ∧
    ∀ n : ℕ, 13 < n →
      (a n : ℤ) = 13 * a (n - 1) - 78 * a (n - 2) + 286 * a (n - 3) - 715 * a (n - 4)
        + 1287 * a (n - 5) - 1716 * a (n - 6) + 1716 * a (n - 7) - 1287 * a (n - 8)
        + 715 * a (n - 9) - 286 * a (n - 10) + 78 * a (n - 11) - 13 * a (n - 12)
        + a (n - 13) := by
  have hgf := gf_of_binomial a strictCounts rfl rfl ha
  rw [numerator_eq] at hgf
  exact ⟨hgf, recurrence_of_gf a hgf⟩

end A249967Formula

end

/- Enumerate. -/
section

namespace A249967Proof

open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem qvec_start : ∀ k : Fin 13,
    qvec k.val 116 = A249967Formula.strictCounts k.val := by decide +kernel

theorem a_eq_binomial_of_certificate
    (hacc : ∀ S : State, (if S = Finset.univ then 1 else 0) = qaccept (classOf S))
    (htrans : ∀ S : State, (strictNext S).val.map classOf = (qtargets (classOf S) : Multiset Q))
    (n : ℕ) :
    OMA.S_oeis_a249967.a n =
      ∑ k ∈ Finset.range 13, A249967Formula.strictCounts k * (n + 1).choose k := by
  have htrans' : ∀ S, (strictNext S).val.map classOf =
      ((qsucc (classOf S)).flatMap (fun e => List.replicate e.2 e.1) : Multiset Q) :=
    htrans
  have hstep : ∀ k < 13, ∀ i : Q,
      A249967Count.weightedSum (qsucc i) (qvec k) = qvec (k + 1) i := by
    intro k hk i
    exact (qvec_succ ⟨k, hk⟩ i).symm
  calc
    _ = statePaths (n + 1) ∅ := a_eq_statePaths n
    _ = A249967Count.loopPaths qsucc qaccept (n + 1) (classOf ∅) :=
      statePaths_eq_loopPaths classOf qsucc qaccept hacc htrans' _ _
    _ = ∑ k ∈ Finset.range 13, qvec k (classOf ∅) * (n + 1).choose k :=
      A249967Count.loopPaths_binomial qsucc qaccept qvec qvec_zero hstep qvec_thirteen _ _
    _ = _ := by
      rw [class_empty]
      apply Finset.sum_congr rfl
      intro k hk
      have h := qvec_start ⟨k, Finset.mem_range.mp hk⟩
      change qvec k 116 = A249967Formula.strictCounts k at h
      rw [h]

end A249967Proof

end

/- Quotient. -/
section

namespace A249967Proof

def ClassCheck (m : ℕ) : Prop :=
  (if decode m = Finset.univ then 1 else 0) = qaccept (classOf (decode m)) ∧
    signature (decode m) = qtargets (classOf (decode m))

instance (m : ℕ) : Decidable (ClassCheck m) := by
  unfold ClassCheck
  infer_instance

theorem class_check_of_blocks
    (blocks : ∀ b : Fin 512, ∀ j : Fin 8, ClassCheck (8 * b.val + j.val))
    (i : Fin 4096) : ClassCheck i.val := by
  have hi := i.isLt
  have h := blocks ⟨i.val / 8, by omega⟩ ⟨i.val % 8, Nat.mod_lt _ (by omega)⟩
  have he : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
  simpa only [he] using h

theorem class_accept_of_checks (hc : ∀ i : Fin 4096, ClassCheck i.val) (S : State) :
    (if S = Finset.univ then 1 else 0) = qaccept (classOf S) := by
  obtain ⟨m, rfl⟩ := decode_surjective S
  exact (hc m).1

theorem class_transitions_of_checks (hc : ∀ i : Fin 4096, ClassCheck i.val) (S : State) :
    (strictNext S).val.map classOf = (qtargets (classOf S) : Multiset Q) := by
  obtain ⟨m, rfl⟩ := decode_surjective S
  have h := congrArg (fun l : List Q => (l : Multiset Q)) (hc m).2
  simp only [signature, forcedKernelSort_coe, maskStrictTargets_eq] at h
  exact h

end A249967Proof

end

/- FastCheck. -/
section

/- Optional decision-procedure refinement; not used by the active certificate. -/
namespace A249967Proof

def windowSignature (S : State) : List Q :=
  forcedKernelSort (windowMaskTargets classCode S)

lemma windowSignature_eq (S : State) : windowSignature S = signature S := by
  simp only [windowSignature, signature, windowMaskTargets_eq]

def FastClassCheck (m : ℕ) : Prop :=
  (if decode m = Finset.univ then 1 else 0) = qaccept (classOf (decode m)) ∧
    windowSignature (decode m) = qtargets (classOf (decode m))

instance (m : ℕ) : Decidable (FastClassCheck m) := by
  unfold FastClassCheck
  infer_instance

lemma fastClassCheck_iff (m : ℕ) : FastClassCheck m ↔ ClassCheck m := by
  unfold FastClassCheck ClassCheck
  rw [windowSignature_eq]

/-- A faster constructive decision procedure for the unchanged certified proposition. -/
def windowMaskDecidable (m : ℕ) : Decidable (ClassCheck m) :=
  decidable_of_iff (FastClassCheck m) (fastClassCheck_iff m)

end A249967Proof

end

/- CertificateFast. -/
section

namespace A249967Proof

local instance (priority := 2000) windowClassCheckInst (m : ℕ) : Decidable (ClassCheck m) :=
  windowMaskDecidable m


/-- Every index in a consecutive interval satisfies the certified predicate. -/
abbrev CheckInterval (start length : ℕ) : Prop :=
  ∀ j : Fin length, ClassCheck (start + j.val)

/-- Join two adjacent equal-length intervals without enumerating their indices. -/
private theorem J {start length : ℕ}
    (left : CheckInterval start length)
    (right : CheckInterval (start + length) length) :
    CheckInterval start (length + length) := by
  intro j
  by_cases hj : j.val < length
  · exact left ⟨j.val, hj⟩
  · have hlt : j.val - length < length := by omega
    have h := right ⟨j.val - length, hlt⟩
    have he : start + length + (j.val - length) = start + j.val := by omega
    simpa only [he] using h

private abbrev I := CheckInterval

/-- A certified singleton is a certified interval of length one. -/
private theorem S {start : ℕ} (h : ClassCheck start) : I start 1 := by
  intro j
  have hj : j.val = 0 := by omega
  simpa only [hj, Nat.add_zero] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b0 : PLift (I 0 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 0 := by decide +kernel
  have c1 : ClassCheck 1 := by decide +kernel
  have c2 : ClassCheck 2 := by decide +kernel
  have c3 : ClassCheck 3 := by decide +kernel
  have c4 : ClassCheck 4 := by decide +kernel
  have c5 : ClassCheck 5 := by decide +kernel
  have c6 : ClassCheck 6 := by decide +kernel
  have c7 : ClassCheck 7 := by decide +kernel
  have c8 : ClassCheck 8 := by decide +kernel
  have c9 : ClassCheck 9 := by decide +kernel
  have c10 : ClassCheck 10 := by decide +kernel
  have c11 : ClassCheck 11 := by decide +kernel
  have c12 : ClassCheck 12 := by decide +kernel
  have c13 : ClassCheck 13 := by decide +kernel
  have c14 : ClassCheck 14 := by decide +kernel
  have c15 : ClassCheck 15 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b1 : PLift (I 16 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 16 := by decide +kernel
  have c1 : ClassCheck 17 := by decide +kernel
  have c2 : ClassCheck 18 := by decide +kernel
  have c3 : ClassCheck 19 := by decide +kernel
  have c4 : ClassCheck 20 := by decide +kernel
  have c5 : ClassCheck 21 := by decide +kernel
  have c6 : ClassCheck 22 := by decide +kernel
  have c7 : ClassCheck 23 := by decide +kernel
  have c8 : ClassCheck 24 := by decide +kernel
  have c9 : ClassCheck 25 := by decide +kernel
  have c10 : ClassCheck 26 := by decide +kernel
  have c11 : ClassCheck 27 := by decide +kernel
  have c12 : ClassCheck 28 := by decide +kernel
  have c13 : ClassCheck 29 := by decide +kernel
  have c14 : ClassCheck 30 := by decide +kernel
  have c15 : ClassCheck 31 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b2 : PLift (I 32 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 32 := by decide +kernel
  have c1 : ClassCheck 33 := by decide +kernel
  have c2 : ClassCheck 34 := by decide +kernel
  have c3 : ClassCheck 35 := by decide +kernel
  have c4 : ClassCheck 36 := by decide +kernel
  have c5 : ClassCheck 37 := by decide +kernel
  have c6 : ClassCheck 38 := by decide +kernel
  have c7 : ClassCheck 39 := by decide +kernel
  have c8 : ClassCheck 40 := by decide +kernel
  have c9 : ClassCheck 41 := by decide +kernel
  have c10 : ClassCheck 42 := by decide +kernel
  have c11 : ClassCheck 43 := by decide +kernel
  have c12 : ClassCheck 44 := by decide +kernel
  have c13 : ClassCheck 45 := by decide +kernel
  have c14 : ClassCheck 46 := by decide +kernel
  have c15 : ClassCheck 47 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b3 : PLift (I 48 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 48 := by decide +kernel
  have c1 : ClassCheck 49 := by decide +kernel
  have c2 : ClassCheck 50 := by decide +kernel
  have c3 : ClassCheck 51 := by decide +kernel
  have c4 : ClassCheck 52 := by decide +kernel
  have c5 : ClassCheck 53 := by decide +kernel
  have c6 : ClassCheck 54 := by decide +kernel
  have c7 : ClassCheck 55 := by decide +kernel
  have c8 : ClassCheck 56 := by decide +kernel
  have c9 : ClassCheck 57 := by decide +kernel
  have c10 : ClassCheck 58 := by decide +kernel
  have c11 : ClassCheck 59 := by decide +kernel
  have c12 : ClassCheck 60 := by decide +kernel
  have c13 : ClassCheck 61 := by decide +kernel
  have c14 : ClassCheck 62 := by decide +kernel
  have c15 : ClassCheck 63 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b4 : PLift (I 64 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 64 := by decide +kernel
  have c1 : ClassCheck 65 := by decide +kernel
  have c2 : ClassCheck 66 := by decide +kernel
  have c3 : ClassCheck 67 := by decide +kernel
  have c4 : ClassCheck 68 := by decide +kernel
  have c5 : ClassCheck 69 := by decide +kernel
  have c6 : ClassCheck 70 := by decide +kernel
  have c7 : ClassCheck 71 := by decide +kernel
  have c8 : ClassCheck 72 := by decide +kernel
  have c9 : ClassCheck 73 := by decide +kernel
  have c10 : ClassCheck 74 := by decide +kernel
  have c11 : ClassCheck 75 := by decide +kernel
  have c12 : ClassCheck 76 := by decide +kernel
  have c13 : ClassCheck 77 := by decide +kernel
  have c14 : ClassCheck 78 := by decide +kernel
  have c15 : ClassCheck 79 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b5 : PLift (I 80 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 80 := by decide +kernel
  have c1 : ClassCheck 81 := by decide +kernel
  have c2 : ClassCheck 82 := by decide +kernel
  have c3 : ClassCheck 83 := by decide +kernel
  have c4 : ClassCheck 84 := by decide +kernel
  have c5 : ClassCheck 85 := by decide +kernel
  have c6 : ClassCheck 86 := by decide +kernel
  have c7 : ClassCheck 87 := by decide +kernel
  have c8 : ClassCheck 88 := by decide +kernel
  have c9 : ClassCheck 89 := by decide +kernel
  have c10 : ClassCheck 90 := by decide +kernel
  have c11 : ClassCheck 91 := by decide +kernel
  have c12 : ClassCheck 92 := by decide +kernel
  have c13 : ClassCheck 93 := by decide +kernel
  have c14 : ClassCheck 94 := by decide +kernel
  have c15 : ClassCheck 95 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b6 : PLift (I 96 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 96 := by decide +kernel
  have c1 : ClassCheck 97 := by decide +kernel
  have c2 : ClassCheck 98 := by decide +kernel
  have c3 : ClassCheck 99 := by decide +kernel
  have c4 : ClassCheck 100 := by decide +kernel
  have c5 : ClassCheck 101 := by decide +kernel
  have c6 : ClassCheck 102 := by decide +kernel
  have c7 : ClassCheck 103 := by decide +kernel
  have c8 : ClassCheck 104 := by decide +kernel
  have c9 : ClassCheck 105 := by decide +kernel
  have c10 : ClassCheck 106 := by decide +kernel
  have c11 : ClassCheck 107 := by decide +kernel
  have c12 : ClassCheck 108 := by decide +kernel
  have c13 : ClassCheck 109 := by decide +kernel
  have c14 : ClassCheck 110 := by decide +kernel
  have c15 : ClassCheck 111 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b7 : PLift (I 112 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 112 := by decide +kernel
  have c1 : ClassCheck 113 := by decide +kernel
  have c2 : ClassCheck 114 := by decide +kernel
  have c3 : ClassCheck 115 := by decide +kernel
  have c4 : ClassCheck 116 := by decide +kernel
  have c5 : ClassCheck 117 := by decide +kernel
  have c6 : ClassCheck 118 := by decide +kernel
  have c7 : ClassCheck 119 := by decide +kernel
  have c8 : ClassCheck 120 := by decide +kernel
  have c9 : ClassCheck 121 := by decide +kernel
  have c10 : ClassCheck 122 := by decide +kernel
  have c11 : ClassCheck 123 := by decide +kernel
  have c12 : ClassCheck 124 := by decide +kernel
  have c13 : ClassCheck 125 := by decide +kernel
  have c14 : ClassCheck 126 := by decide +kernel
  have c15 : ClassCheck 127 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b8 : PLift (I 128 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 128 := by decide +kernel
  have c1 : ClassCheck 129 := by decide +kernel
  have c2 : ClassCheck 130 := by decide +kernel
  have c3 : ClassCheck 131 := by decide +kernel
  have c4 : ClassCheck 132 := by decide +kernel
  have c5 : ClassCheck 133 := by decide +kernel
  have c6 : ClassCheck 134 := by decide +kernel
  have c7 : ClassCheck 135 := by decide +kernel
  have c8 : ClassCheck 136 := by decide +kernel
  have c9 : ClassCheck 137 := by decide +kernel
  have c10 : ClassCheck 138 := by decide +kernel
  have c11 : ClassCheck 139 := by decide +kernel
  have c12 : ClassCheck 140 := by decide +kernel
  have c13 : ClassCheck 141 := by decide +kernel
  have c14 : ClassCheck 142 := by decide +kernel
  have c15 : ClassCheck 143 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b9 : PLift (I 144 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 144 := by decide +kernel
  have c1 : ClassCheck 145 := by decide +kernel
  have c2 : ClassCheck 146 := by decide +kernel
  have c3 : ClassCheck 147 := by decide +kernel
  have c4 : ClassCheck 148 := by decide +kernel
  have c5 : ClassCheck 149 := by decide +kernel
  have c6 : ClassCheck 150 := by decide +kernel
  have c7 : ClassCheck 151 := by decide +kernel
  have c8 : ClassCheck 152 := by decide +kernel
  have c9 : ClassCheck 153 := by decide +kernel
  have c10 : ClassCheck 154 := by decide +kernel
  have c11 : ClassCheck 155 := by decide +kernel
  have c12 : ClassCheck 156 := by decide +kernel
  have c13 : ClassCheck 157 := by decide +kernel
  have c14 : ClassCheck 158 := by decide +kernel
  have c15 : ClassCheck 159 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b10 : PLift (I 160 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 160 := by decide +kernel
  have c1 : ClassCheck 161 := by decide +kernel
  have c2 : ClassCheck 162 := by decide +kernel
  have c3 : ClassCheck 163 := by decide +kernel
  have c4 : ClassCheck 164 := by decide +kernel
  have c5 : ClassCheck 165 := by decide +kernel
  have c6 : ClassCheck 166 := by decide +kernel
  have c7 : ClassCheck 167 := by decide +kernel
  have c8 : ClassCheck 168 := by decide +kernel
  have c9 : ClassCheck 169 := by decide +kernel
  have c10 : ClassCheck 170 := by decide +kernel
  have c11 : ClassCheck 171 := by decide +kernel
  have c12 : ClassCheck 172 := by decide +kernel
  have c13 : ClassCheck 173 := by decide +kernel
  have c14 : ClassCheck 174 := by decide +kernel
  have c15 : ClassCheck 175 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b11 : PLift (I 176 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 176 := by decide +kernel
  have c1 : ClassCheck 177 := by decide +kernel
  have c2 : ClassCheck 178 := by decide +kernel
  have c3 : ClassCheck 179 := by decide +kernel
  have c4 : ClassCheck 180 := by decide +kernel
  have c5 : ClassCheck 181 := by decide +kernel
  have c6 : ClassCheck 182 := by decide +kernel
  have c7 : ClassCheck 183 := by decide +kernel
  have c8 : ClassCheck 184 := by decide +kernel
  have c9 : ClassCheck 185 := by decide +kernel
  have c10 : ClassCheck 186 := by decide +kernel
  have c11 : ClassCheck 187 := by decide +kernel
  have c12 : ClassCheck 188 := by decide +kernel
  have c13 : ClassCheck 189 := by decide +kernel
  have c14 : ClassCheck 190 := by decide +kernel
  have c15 : ClassCheck 191 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b12 : PLift (I 192 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 192 := by decide +kernel
  have c1 : ClassCheck 193 := by decide +kernel
  have c2 : ClassCheck 194 := by decide +kernel
  have c3 : ClassCheck 195 := by decide +kernel
  have c4 : ClassCheck 196 := by decide +kernel
  have c5 : ClassCheck 197 := by decide +kernel
  have c6 : ClassCheck 198 := by decide +kernel
  have c7 : ClassCheck 199 := by decide +kernel
  have c8 : ClassCheck 200 := by decide +kernel
  have c9 : ClassCheck 201 := by decide +kernel
  have c10 : ClassCheck 202 := by decide +kernel
  have c11 : ClassCheck 203 := by decide +kernel
  have c12 : ClassCheck 204 := by decide +kernel
  have c13 : ClassCheck 205 := by decide +kernel
  have c14 : ClassCheck 206 := by decide +kernel
  have c15 : ClassCheck 207 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b13 : PLift (I 208 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 208 := by decide +kernel
  have c1 : ClassCheck 209 := by decide +kernel
  have c2 : ClassCheck 210 := by decide +kernel
  have c3 : ClassCheck 211 := by decide +kernel
  have c4 : ClassCheck 212 := by decide +kernel
  have c5 : ClassCheck 213 := by decide +kernel
  have c6 : ClassCheck 214 := by decide +kernel
  have c7 : ClassCheck 215 := by decide +kernel
  have c8 : ClassCheck 216 := by decide +kernel
  have c9 : ClassCheck 217 := by decide +kernel
  have c10 : ClassCheck 218 := by decide +kernel
  have c11 : ClassCheck 219 := by decide +kernel
  have c12 : ClassCheck 220 := by decide +kernel
  have c13 : ClassCheck 221 := by decide +kernel
  have c14 : ClassCheck 222 := by decide +kernel
  have c15 : ClassCheck 223 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b14 : PLift (I 224 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 224 := by decide +kernel
  have c1 : ClassCheck 225 := by decide +kernel
  have c2 : ClassCheck 226 := by decide +kernel
  have c3 : ClassCheck 227 := by decide +kernel
  have c4 : ClassCheck 228 := by decide +kernel
  have c5 : ClassCheck 229 := by decide +kernel
  have c6 : ClassCheck 230 := by decide +kernel
  have c7 : ClassCheck 231 := by decide +kernel
  have c8 : ClassCheck 232 := by decide +kernel
  have c9 : ClassCheck 233 := by decide +kernel
  have c10 : ClassCheck 234 := by decide +kernel
  have c11 : ClassCheck 235 := by decide +kernel
  have c12 : ClassCheck 236 := by decide +kernel
  have c13 : ClassCheck 237 := by decide +kernel
  have c14 : ClassCheck 238 := by decide +kernel
  have c15 : ClassCheck 239 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b15 : PLift (I 240 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 240 := by decide +kernel
  have c1 : ClassCheck 241 := by decide +kernel
  have c2 : ClassCheck 242 := by decide +kernel
  have c3 : ClassCheck 243 := by decide +kernel
  have c4 : ClassCheck 244 := by decide +kernel
  have c5 : ClassCheck 245 := by decide +kernel
  have c6 : ClassCheck 246 := by decide +kernel
  have c7 : ClassCheck 247 := by decide +kernel
  have c8 : ClassCheck 248 := by decide +kernel
  have c9 : ClassCheck 249 := by decide +kernel
  have c10 : ClassCheck 250 := by decide +kernel
  have c11 : ClassCheck 251 := by decide +kernel
  have c12 : ClassCheck 252 := by decide +kernel
  have c13 : ClassCheck 253 := by decide +kernel
  have c14 : ClassCheck 254 := by decide +kernel
  have c15 : ClassCheck 255 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b16 : PLift (I 256 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 256 := by decide +kernel
  have c1 : ClassCheck 257 := by decide +kernel
  have c2 : ClassCheck 258 := by decide +kernel
  have c3 : ClassCheck 259 := by decide +kernel
  have c4 : ClassCheck 260 := by decide +kernel
  have c5 : ClassCheck 261 := by decide +kernel
  have c6 : ClassCheck 262 := by decide +kernel
  have c7 : ClassCheck 263 := by decide +kernel
  have c8 : ClassCheck 264 := by decide +kernel
  have c9 : ClassCheck 265 := by decide +kernel
  have c10 : ClassCheck 266 := by decide +kernel
  have c11 : ClassCheck 267 := by decide +kernel
  have c12 : ClassCheck 268 := by decide +kernel
  have c13 : ClassCheck 269 := by decide +kernel
  have c14 : ClassCheck 270 := by decide +kernel
  have c15 : ClassCheck 271 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b17 : PLift (I 272 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 272 := by decide +kernel
  have c1 : ClassCheck 273 := by decide +kernel
  have c2 : ClassCheck 274 := by decide +kernel
  have c3 : ClassCheck 275 := by decide +kernel
  have c4 : ClassCheck 276 := by decide +kernel
  have c5 : ClassCheck 277 := by decide +kernel
  have c6 : ClassCheck 278 := by decide +kernel
  have c7 : ClassCheck 279 := by decide +kernel
  have c8 : ClassCheck 280 := by decide +kernel
  have c9 : ClassCheck 281 := by decide +kernel
  have c10 : ClassCheck 282 := by decide +kernel
  have c11 : ClassCheck 283 := by decide +kernel
  have c12 : ClassCheck 284 := by decide +kernel
  have c13 : ClassCheck 285 := by decide +kernel
  have c14 : ClassCheck 286 := by decide +kernel
  have c15 : ClassCheck 287 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b18 : PLift (I 288 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 288 := by decide +kernel
  have c1 : ClassCheck 289 := by decide +kernel
  have c2 : ClassCheck 290 := by decide +kernel
  have c3 : ClassCheck 291 := by decide +kernel
  have c4 : ClassCheck 292 := by decide +kernel
  have c5 : ClassCheck 293 := by decide +kernel
  have c6 : ClassCheck 294 := by decide +kernel
  have c7 : ClassCheck 295 := by decide +kernel
  have c8 : ClassCheck 296 := by decide +kernel
  have c9 : ClassCheck 297 := by decide +kernel
  have c10 : ClassCheck 298 := by decide +kernel
  have c11 : ClassCheck 299 := by decide +kernel
  have c12 : ClassCheck 300 := by decide +kernel
  have c13 : ClassCheck 301 := by decide +kernel
  have c14 : ClassCheck 302 := by decide +kernel
  have c15 : ClassCheck 303 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b19 : PLift (I 304 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 304 := by decide +kernel
  have c1 : ClassCheck 305 := by decide +kernel
  have c2 : ClassCheck 306 := by decide +kernel
  have c3 : ClassCheck 307 := by decide +kernel
  have c4 : ClassCheck 308 := by decide +kernel
  have c5 : ClassCheck 309 := by decide +kernel
  have c6 : ClassCheck 310 := by decide +kernel
  have c7 : ClassCheck 311 := by decide +kernel
  have c8 : ClassCheck 312 := by decide +kernel
  have c9 : ClassCheck 313 := by decide +kernel
  have c10 : ClassCheck 314 := by decide +kernel
  have c11 : ClassCheck 315 := by decide +kernel
  have c12 : ClassCheck 316 := by decide +kernel
  have c13 : ClassCheck 317 := by decide +kernel
  have c14 : ClassCheck 318 := by decide +kernel
  have c15 : ClassCheck 319 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b20 : PLift (I 320 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 320 := by decide +kernel
  have c1 : ClassCheck 321 := by decide +kernel
  have c2 : ClassCheck 322 := by decide +kernel
  have c3 : ClassCheck 323 := by decide +kernel
  have c4 : ClassCheck 324 := by decide +kernel
  have c5 : ClassCheck 325 := by decide +kernel
  have c6 : ClassCheck 326 := by decide +kernel
  have c7 : ClassCheck 327 := by decide +kernel
  have c8 : ClassCheck 328 := by decide +kernel
  have c9 : ClassCheck 329 := by decide +kernel
  have c10 : ClassCheck 330 := by decide +kernel
  have c11 : ClassCheck 331 := by decide +kernel
  have c12 : ClassCheck 332 := by decide +kernel
  have c13 : ClassCheck 333 := by decide +kernel
  have c14 : ClassCheck 334 := by decide +kernel
  have c15 : ClassCheck 335 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b21 : PLift (I 336 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 336 := by decide +kernel
  have c1 : ClassCheck 337 := by decide +kernel
  have c2 : ClassCheck 338 := by decide +kernel
  have c3 : ClassCheck 339 := by decide +kernel
  have c4 : ClassCheck 340 := by decide +kernel
  have c5 : ClassCheck 341 := by decide +kernel
  have c6 : ClassCheck 342 := by decide +kernel
  have c7 : ClassCheck 343 := by decide +kernel
  have c8 : ClassCheck 344 := by decide +kernel
  have c9 : ClassCheck 345 := by decide +kernel
  have c10 : ClassCheck 346 := by decide +kernel
  have c11 : ClassCheck 347 := by decide +kernel
  have c12 : ClassCheck 348 := by decide +kernel
  have c13 : ClassCheck 349 := by decide +kernel
  have c14 : ClassCheck 350 := by decide +kernel
  have c15 : ClassCheck 351 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b22 : PLift (I 352 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 352 := by decide +kernel
  have c1 : ClassCheck 353 := by decide +kernel
  have c2 : ClassCheck 354 := by decide +kernel
  have c3 : ClassCheck 355 := by decide +kernel
  have c4 : ClassCheck 356 := by decide +kernel
  have c5 : ClassCheck 357 := by decide +kernel
  have c6 : ClassCheck 358 := by decide +kernel
  have c7 : ClassCheck 359 := by decide +kernel
  have c8 : ClassCheck 360 := by decide +kernel
  have c9 : ClassCheck 361 := by decide +kernel
  have c10 : ClassCheck 362 := by decide +kernel
  have c11 : ClassCheck 363 := by decide +kernel
  have c12 : ClassCheck 364 := by decide +kernel
  have c13 : ClassCheck 365 := by decide +kernel
  have c14 : ClassCheck 366 := by decide +kernel
  have c15 : ClassCheck 367 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b23 : PLift (I 368 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 368 := by decide +kernel
  have c1 : ClassCheck 369 := by decide +kernel
  have c2 : ClassCheck 370 := by decide +kernel
  have c3 : ClassCheck 371 := by decide +kernel
  have c4 : ClassCheck 372 := by decide +kernel
  have c5 : ClassCheck 373 := by decide +kernel
  have c6 : ClassCheck 374 := by decide +kernel
  have c7 : ClassCheck 375 := by decide +kernel
  have c8 : ClassCheck 376 := by decide +kernel
  have c9 : ClassCheck 377 := by decide +kernel
  have c10 : ClassCheck 378 := by decide +kernel
  have c11 : ClassCheck 379 := by decide +kernel
  have c12 : ClassCheck 380 := by decide +kernel
  have c13 : ClassCheck 381 := by decide +kernel
  have c14 : ClassCheck 382 := by decide +kernel
  have c15 : ClassCheck 383 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b24 : PLift (I 384 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 384 := by decide +kernel
  have c1 : ClassCheck 385 := by decide +kernel
  have c2 : ClassCheck 386 := by decide +kernel
  have c3 : ClassCheck 387 := by decide +kernel
  have c4 : ClassCheck 388 := by decide +kernel
  have c5 : ClassCheck 389 := by decide +kernel
  have c6 : ClassCheck 390 := by decide +kernel
  have c7 : ClassCheck 391 := by decide +kernel
  have c8 : ClassCheck 392 := by decide +kernel
  have c9 : ClassCheck 393 := by decide +kernel
  have c10 : ClassCheck 394 := by decide +kernel
  have c11 : ClassCheck 395 := by decide +kernel
  have c12 : ClassCheck 396 := by decide +kernel
  have c13 : ClassCheck 397 := by decide +kernel
  have c14 : ClassCheck 398 := by decide +kernel
  have c15 : ClassCheck 399 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b25 : PLift (I 400 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 400 := by decide +kernel
  have c1 : ClassCheck 401 := by decide +kernel
  have c2 : ClassCheck 402 := by decide +kernel
  have c3 : ClassCheck 403 := by decide +kernel
  have c4 : ClassCheck 404 := by decide +kernel
  have c5 : ClassCheck 405 := by decide +kernel
  have c6 : ClassCheck 406 := by decide +kernel
  have c7 : ClassCheck 407 := by decide +kernel
  have c8 : ClassCheck 408 := by decide +kernel
  have c9 : ClassCheck 409 := by decide +kernel
  have c10 : ClassCheck 410 := by decide +kernel
  have c11 : ClassCheck 411 := by decide +kernel
  have c12 : ClassCheck 412 := by decide +kernel
  have c13 : ClassCheck 413 := by decide +kernel
  have c14 : ClassCheck 414 := by decide +kernel
  have c15 : ClassCheck 415 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b26 : PLift (I 416 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 416 := by decide +kernel
  have c1 : ClassCheck 417 := by decide +kernel
  have c2 : ClassCheck 418 := by decide +kernel
  have c3 : ClassCheck 419 := by decide +kernel
  have c4 : ClassCheck 420 := by decide +kernel
  have c5 : ClassCheck 421 := by decide +kernel
  have c6 : ClassCheck 422 := by decide +kernel
  have c7 : ClassCheck 423 := by decide +kernel
  have c8 : ClassCheck 424 := by decide +kernel
  have c9 : ClassCheck 425 := by decide +kernel
  have c10 : ClassCheck 426 := by decide +kernel
  have c11 : ClassCheck 427 := by decide +kernel
  have c12 : ClassCheck 428 := by decide +kernel
  have c13 : ClassCheck 429 := by decide +kernel
  have c14 : ClassCheck 430 := by decide +kernel
  have c15 : ClassCheck 431 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b27 : PLift (I 432 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 432 := by decide +kernel
  have c1 : ClassCheck 433 := by decide +kernel
  have c2 : ClassCheck 434 := by decide +kernel
  have c3 : ClassCheck 435 := by decide +kernel
  have c4 : ClassCheck 436 := by decide +kernel
  have c5 : ClassCheck 437 := by decide +kernel
  have c6 : ClassCheck 438 := by decide +kernel
  have c7 : ClassCheck 439 := by decide +kernel
  have c8 : ClassCheck 440 := by decide +kernel
  have c9 : ClassCheck 441 := by decide +kernel
  have c10 : ClassCheck 442 := by decide +kernel
  have c11 : ClassCheck 443 := by decide +kernel
  have c12 : ClassCheck 444 := by decide +kernel
  have c13 : ClassCheck 445 := by decide +kernel
  have c14 : ClassCheck 446 := by decide +kernel
  have c15 : ClassCheck 447 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b28 : PLift (I 448 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 448 := by decide +kernel
  have c1 : ClassCheck 449 := by decide +kernel
  have c2 : ClassCheck 450 := by decide +kernel
  have c3 : ClassCheck 451 := by decide +kernel
  have c4 : ClassCheck 452 := by decide +kernel
  have c5 : ClassCheck 453 := by decide +kernel
  have c6 : ClassCheck 454 := by decide +kernel
  have c7 : ClassCheck 455 := by decide +kernel
  have c8 : ClassCheck 456 := by decide +kernel
  have c9 : ClassCheck 457 := by decide +kernel
  have c10 : ClassCheck 458 := by decide +kernel
  have c11 : ClassCheck 459 := by decide +kernel
  have c12 : ClassCheck 460 := by decide +kernel
  have c13 : ClassCheck 461 := by decide +kernel
  have c14 : ClassCheck 462 := by decide +kernel
  have c15 : ClassCheck 463 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b29 : PLift (I 464 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 464 := by decide +kernel
  have c1 : ClassCheck 465 := by decide +kernel
  have c2 : ClassCheck 466 := by decide +kernel
  have c3 : ClassCheck 467 := by decide +kernel
  have c4 : ClassCheck 468 := by decide +kernel
  have c5 : ClassCheck 469 := by decide +kernel
  have c6 : ClassCheck 470 := by decide +kernel
  have c7 : ClassCheck 471 := by decide +kernel
  have c8 : ClassCheck 472 := by decide +kernel
  have c9 : ClassCheck 473 := by decide +kernel
  have c10 : ClassCheck 474 := by decide +kernel
  have c11 : ClassCheck 475 := by decide +kernel
  have c12 : ClassCheck 476 := by decide +kernel
  have c13 : ClassCheck 477 := by decide +kernel
  have c14 : ClassCheck 478 := by decide +kernel
  have c15 : ClassCheck 479 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b30 : PLift (I 480 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 480 := by decide +kernel
  have c1 : ClassCheck 481 := by decide +kernel
  have c2 : ClassCheck 482 := by decide +kernel
  have c3 : ClassCheck 483 := by decide +kernel
  have c4 : ClassCheck 484 := by decide +kernel
  have c5 : ClassCheck 485 := by decide +kernel
  have c6 : ClassCheck 486 := by decide +kernel
  have c7 : ClassCheck 487 := by decide +kernel
  have c8 : ClassCheck 488 := by decide +kernel
  have c9 : ClassCheck 489 := by decide +kernel
  have c10 : ClassCheck 490 := by decide +kernel
  have c11 : ClassCheck 491 := by decide +kernel
  have c12 : ClassCheck 492 := by decide +kernel
  have c13 : ClassCheck 493 := by decide +kernel
  have c14 : ClassCheck 494 := by decide +kernel
  have c15 : ClassCheck 495 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b31 : PLift (I 496 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 496 := by decide +kernel
  have c1 : ClassCheck 497 := by decide +kernel
  have c2 : ClassCheck 498 := by decide +kernel
  have c3 : ClassCheck 499 := by decide +kernel
  have c4 : ClassCheck 500 := by decide +kernel
  have c5 : ClassCheck 501 := by decide +kernel
  have c6 : ClassCheck 502 := by decide +kernel
  have c7 : ClassCheck 503 := by decide +kernel
  have c8 : ClassCheck 504 := by decide +kernel
  have c9 : ClassCheck 505 := by decide +kernel
  have c10 : ClassCheck 506 := by decide +kernel
  have c11 : ClassCheck 507 := by decide +kernel
  have c12 : ClassCheck 508 := by decide +kernel
  have c13 : ClassCheck 509 := by decide +kernel
  have c14 : ClassCheck 510 := by decide +kernel
  have c15 : ClassCheck 511 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b32 : PLift (I 512 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 512 := by decide +kernel
  have c1 : ClassCheck 513 := by decide +kernel
  have c2 : ClassCheck 514 := by decide +kernel
  have c3 : ClassCheck 515 := by decide +kernel
  have c4 : ClassCheck 516 := by decide +kernel
  have c5 : ClassCheck 517 := by decide +kernel
  have c6 : ClassCheck 518 := by decide +kernel
  have c7 : ClassCheck 519 := by decide +kernel
  have c8 : ClassCheck 520 := by decide +kernel
  have c9 : ClassCheck 521 := by decide +kernel
  have c10 : ClassCheck 522 := by decide +kernel
  have c11 : ClassCheck 523 := by decide +kernel
  have c12 : ClassCheck 524 := by decide +kernel
  have c13 : ClassCheck 525 := by decide +kernel
  have c14 : ClassCheck 526 := by decide +kernel
  have c15 : ClassCheck 527 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b33 : PLift (I 528 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 528 := by decide +kernel
  have c1 : ClassCheck 529 := by decide +kernel
  have c2 : ClassCheck 530 := by decide +kernel
  have c3 : ClassCheck 531 := by decide +kernel
  have c4 : ClassCheck 532 := by decide +kernel
  have c5 : ClassCheck 533 := by decide +kernel
  have c6 : ClassCheck 534 := by decide +kernel
  have c7 : ClassCheck 535 := by decide +kernel
  have c8 : ClassCheck 536 := by decide +kernel
  have c9 : ClassCheck 537 := by decide +kernel
  have c10 : ClassCheck 538 := by decide +kernel
  have c11 : ClassCheck 539 := by decide +kernel
  have c12 : ClassCheck 540 := by decide +kernel
  have c13 : ClassCheck 541 := by decide +kernel
  have c14 : ClassCheck 542 := by decide +kernel
  have c15 : ClassCheck 543 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b34 : PLift (I 544 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 544 := by decide +kernel
  have c1 : ClassCheck 545 := by decide +kernel
  have c2 : ClassCheck 546 := by decide +kernel
  have c3 : ClassCheck 547 := by decide +kernel
  have c4 : ClassCheck 548 := by decide +kernel
  have c5 : ClassCheck 549 := by decide +kernel
  have c6 : ClassCheck 550 := by decide +kernel
  have c7 : ClassCheck 551 := by decide +kernel
  have c8 : ClassCheck 552 := by decide +kernel
  have c9 : ClassCheck 553 := by decide +kernel
  have c10 : ClassCheck 554 := by decide +kernel
  have c11 : ClassCheck 555 := by decide +kernel
  have c12 : ClassCheck 556 := by decide +kernel
  have c13 : ClassCheck 557 := by decide +kernel
  have c14 : ClassCheck 558 := by decide +kernel
  have c15 : ClassCheck 559 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b35 : PLift (I 560 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 560 := by decide +kernel
  have c1 : ClassCheck 561 := by decide +kernel
  have c2 : ClassCheck 562 := by decide +kernel
  have c3 : ClassCheck 563 := by decide +kernel
  have c4 : ClassCheck 564 := by decide +kernel
  have c5 : ClassCheck 565 := by decide +kernel
  have c6 : ClassCheck 566 := by decide +kernel
  have c7 : ClassCheck 567 := by decide +kernel
  have c8 : ClassCheck 568 := by decide +kernel
  have c9 : ClassCheck 569 := by decide +kernel
  have c10 : ClassCheck 570 := by decide +kernel
  have c11 : ClassCheck 571 := by decide +kernel
  have c12 : ClassCheck 572 := by decide +kernel
  have c13 : ClassCheck 573 := by decide +kernel
  have c14 : ClassCheck 574 := by decide +kernel
  have c15 : ClassCheck 575 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b36 : PLift (I 576 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 576 := by decide +kernel
  have c1 : ClassCheck 577 := by decide +kernel
  have c2 : ClassCheck 578 := by decide +kernel
  have c3 : ClassCheck 579 := by decide +kernel
  have c4 : ClassCheck 580 := by decide +kernel
  have c5 : ClassCheck 581 := by decide +kernel
  have c6 : ClassCheck 582 := by decide +kernel
  have c7 : ClassCheck 583 := by decide +kernel
  have c8 : ClassCheck 584 := by decide +kernel
  have c9 : ClassCheck 585 := by decide +kernel
  have c10 : ClassCheck 586 := by decide +kernel
  have c11 : ClassCheck 587 := by decide +kernel
  have c12 : ClassCheck 588 := by decide +kernel
  have c13 : ClassCheck 589 := by decide +kernel
  have c14 : ClassCheck 590 := by decide +kernel
  have c15 : ClassCheck 591 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b37 : PLift (I 592 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 592 := by decide +kernel
  have c1 : ClassCheck 593 := by decide +kernel
  have c2 : ClassCheck 594 := by decide +kernel
  have c3 : ClassCheck 595 := by decide +kernel
  have c4 : ClassCheck 596 := by decide +kernel
  have c5 : ClassCheck 597 := by decide +kernel
  have c6 : ClassCheck 598 := by decide +kernel
  have c7 : ClassCheck 599 := by decide +kernel
  have c8 : ClassCheck 600 := by decide +kernel
  have c9 : ClassCheck 601 := by decide +kernel
  have c10 : ClassCheck 602 := by decide +kernel
  have c11 : ClassCheck 603 := by decide +kernel
  have c12 : ClassCheck 604 := by decide +kernel
  have c13 : ClassCheck 605 := by decide +kernel
  have c14 : ClassCheck 606 := by decide +kernel
  have c15 : ClassCheck 607 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b38 : PLift (I 608 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 608 := by decide +kernel
  have c1 : ClassCheck 609 := by decide +kernel
  have c2 : ClassCheck 610 := by decide +kernel
  have c3 : ClassCheck 611 := by decide +kernel
  have c4 : ClassCheck 612 := by decide +kernel
  have c5 : ClassCheck 613 := by decide +kernel
  have c6 : ClassCheck 614 := by decide +kernel
  have c7 : ClassCheck 615 := by decide +kernel
  have c8 : ClassCheck 616 := by decide +kernel
  have c9 : ClassCheck 617 := by decide +kernel
  have c10 : ClassCheck 618 := by decide +kernel
  have c11 : ClassCheck 619 := by decide +kernel
  have c12 : ClassCheck 620 := by decide +kernel
  have c13 : ClassCheck 621 := by decide +kernel
  have c14 : ClassCheck 622 := by decide +kernel
  have c15 : ClassCheck 623 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b39 : PLift (I 624 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 624 := by decide +kernel
  have c1 : ClassCheck 625 := by decide +kernel
  have c2 : ClassCheck 626 := by decide +kernel
  have c3 : ClassCheck 627 := by decide +kernel
  have c4 : ClassCheck 628 := by decide +kernel
  have c5 : ClassCheck 629 := by decide +kernel
  have c6 : ClassCheck 630 := by decide +kernel
  have c7 : ClassCheck 631 := by decide +kernel
  have c8 : ClassCheck 632 := by decide +kernel
  have c9 : ClassCheck 633 := by decide +kernel
  have c10 : ClassCheck 634 := by decide +kernel
  have c11 : ClassCheck 635 := by decide +kernel
  have c12 : ClassCheck 636 := by decide +kernel
  have c13 : ClassCheck 637 := by decide +kernel
  have c14 : ClassCheck 638 := by decide +kernel
  have c15 : ClassCheck 639 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b40 : PLift (I 640 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 640 := by decide +kernel
  have c1 : ClassCheck 641 := by decide +kernel
  have c2 : ClassCheck 642 := by decide +kernel
  have c3 : ClassCheck 643 := by decide +kernel
  have c4 : ClassCheck 644 := by decide +kernel
  have c5 : ClassCheck 645 := by decide +kernel
  have c6 : ClassCheck 646 := by decide +kernel
  have c7 : ClassCheck 647 := by decide +kernel
  have c8 : ClassCheck 648 := by decide +kernel
  have c9 : ClassCheck 649 := by decide +kernel
  have c10 : ClassCheck 650 := by decide +kernel
  have c11 : ClassCheck 651 := by decide +kernel
  have c12 : ClassCheck 652 := by decide +kernel
  have c13 : ClassCheck 653 := by decide +kernel
  have c14 : ClassCheck 654 := by decide +kernel
  have c15 : ClassCheck 655 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b41 : PLift (I 656 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 656 := by decide +kernel
  have c1 : ClassCheck 657 := by decide +kernel
  have c2 : ClassCheck 658 := by decide +kernel
  have c3 : ClassCheck 659 := by decide +kernel
  have c4 : ClassCheck 660 := by decide +kernel
  have c5 : ClassCheck 661 := by decide +kernel
  have c6 : ClassCheck 662 := by decide +kernel
  have c7 : ClassCheck 663 := by decide +kernel
  have c8 : ClassCheck 664 := by decide +kernel
  have c9 : ClassCheck 665 := by decide +kernel
  have c10 : ClassCheck 666 := by decide +kernel
  have c11 : ClassCheck 667 := by decide +kernel
  have c12 : ClassCheck 668 := by decide +kernel
  have c13 : ClassCheck 669 := by decide +kernel
  have c14 : ClassCheck 670 := by decide +kernel
  have c15 : ClassCheck 671 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b42 : PLift (I 672 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 672 := by decide +kernel
  have c1 : ClassCheck 673 := by decide +kernel
  have c2 : ClassCheck 674 := by decide +kernel
  have c3 : ClassCheck 675 := by decide +kernel
  have c4 : ClassCheck 676 := by decide +kernel
  have c5 : ClassCheck 677 := by decide +kernel
  have c6 : ClassCheck 678 := by decide +kernel
  have c7 : ClassCheck 679 := by decide +kernel
  have c8 : ClassCheck 680 := by decide +kernel
  have c9 : ClassCheck 681 := by decide +kernel
  have c10 : ClassCheck 682 := by decide +kernel
  have c11 : ClassCheck 683 := by decide +kernel
  have c12 : ClassCheck 684 := by decide +kernel
  have c13 : ClassCheck 685 := by decide +kernel
  have c14 : ClassCheck 686 := by decide +kernel
  have c15 : ClassCheck 687 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b43 : PLift (I 688 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 688 := by decide +kernel
  have c1 : ClassCheck 689 := by decide +kernel
  have c2 : ClassCheck 690 := by decide +kernel
  have c3 : ClassCheck 691 := by decide +kernel
  have c4 : ClassCheck 692 := by decide +kernel
  have c5 : ClassCheck 693 := by decide +kernel
  have c6 : ClassCheck 694 := by decide +kernel
  have c7 : ClassCheck 695 := by decide +kernel
  have c8 : ClassCheck 696 := by decide +kernel
  have c9 : ClassCheck 697 := by decide +kernel
  have c10 : ClassCheck 698 := by decide +kernel
  have c11 : ClassCheck 699 := by decide +kernel
  have c12 : ClassCheck 700 := by decide +kernel
  have c13 : ClassCheck 701 := by decide +kernel
  have c14 : ClassCheck 702 := by decide +kernel
  have c15 : ClassCheck 703 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b44 : PLift (I 704 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 704 := by decide +kernel
  have c1 : ClassCheck 705 := by decide +kernel
  have c2 : ClassCheck 706 := by decide +kernel
  have c3 : ClassCheck 707 := by decide +kernel
  have c4 : ClassCheck 708 := by decide +kernel
  have c5 : ClassCheck 709 := by decide +kernel
  have c6 : ClassCheck 710 := by decide +kernel
  have c7 : ClassCheck 711 := by decide +kernel
  have c8 : ClassCheck 712 := by decide +kernel
  have c9 : ClassCheck 713 := by decide +kernel
  have c10 : ClassCheck 714 := by decide +kernel
  have c11 : ClassCheck 715 := by decide +kernel
  have c12 : ClassCheck 716 := by decide +kernel
  have c13 : ClassCheck 717 := by decide +kernel
  have c14 : ClassCheck 718 := by decide +kernel
  have c15 : ClassCheck 719 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b45 : PLift (I 720 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 720 := by decide +kernel
  have c1 : ClassCheck 721 := by decide +kernel
  have c2 : ClassCheck 722 := by decide +kernel
  have c3 : ClassCheck 723 := by decide +kernel
  have c4 : ClassCheck 724 := by decide +kernel
  have c5 : ClassCheck 725 := by decide +kernel
  have c6 : ClassCheck 726 := by decide +kernel
  have c7 : ClassCheck 727 := by decide +kernel
  have c8 : ClassCheck 728 := by decide +kernel
  have c9 : ClassCheck 729 := by decide +kernel
  have c10 : ClassCheck 730 := by decide +kernel
  have c11 : ClassCheck 731 := by decide +kernel
  have c12 : ClassCheck 732 := by decide +kernel
  have c13 : ClassCheck 733 := by decide +kernel
  have c14 : ClassCheck 734 := by decide +kernel
  have c15 : ClassCheck 735 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b46 : PLift (I 736 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 736 := by decide +kernel
  have c1 : ClassCheck 737 := by decide +kernel
  have c2 : ClassCheck 738 := by decide +kernel
  have c3 : ClassCheck 739 := by decide +kernel
  have c4 : ClassCheck 740 := by decide +kernel
  have c5 : ClassCheck 741 := by decide +kernel
  have c6 : ClassCheck 742 := by decide +kernel
  have c7 : ClassCheck 743 := by decide +kernel
  have c8 : ClassCheck 744 := by decide +kernel
  have c9 : ClassCheck 745 := by decide +kernel
  have c10 : ClassCheck 746 := by decide +kernel
  have c11 : ClassCheck 747 := by decide +kernel
  have c12 : ClassCheck 748 := by decide +kernel
  have c13 : ClassCheck 749 := by decide +kernel
  have c14 : ClassCheck 750 := by decide +kernel
  have c15 : ClassCheck 751 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b47 : PLift (I 752 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 752 := by decide +kernel
  have c1 : ClassCheck 753 := by decide +kernel
  have c2 : ClassCheck 754 := by decide +kernel
  have c3 : ClassCheck 755 := by decide +kernel
  have c4 : ClassCheck 756 := by decide +kernel
  have c5 : ClassCheck 757 := by decide +kernel
  have c6 : ClassCheck 758 := by decide +kernel
  have c7 : ClassCheck 759 := by decide +kernel
  have c8 : ClassCheck 760 := by decide +kernel
  have c9 : ClassCheck 761 := by decide +kernel
  have c10 : ClassCheck 762 := by decide +kernel
  have c11 : ClassCheck 763 := by decide +kernel
  have c12 : ClassCheck 764 := by decide +kernel
  have c13 : ClassCheck 765 := by decide +kernel
  have c14 : ClassCheck 766 := by decide +kernel
  have c15 : ClassCheck 767 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b48 : PLift (I 768 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 768 := by decide +kernel
  have c1 : ClassCheck 769 := by decide +kernel
  have c2 : ClassCheck 770 := by decide +kernel
  have c3 : ClassCheck 771 := by decide +kernel
  have c4 : ClassCheck 772 := by decide +kernel
  have c5 : ClassCheck 773 := by decide +kernel
  have c6 : ClassCheck 774 := by decide +kernel
  have c7 : ClassCheck 775 := by decide +kernel
  have c8 : ClassCheck 776 := by decide +kernel
  have c9 : ClassCheck 777 := by decide +kernel
  have c10 : ClassCheck 778 := by decide +kernel
  have c11 : ClassCheck 779 := by decide +kernel
  have c12 : ClassCheck 780 := by decide +kernel
  have c13 : ClassCheck 781 := by decide +kernel
  have c14 : ClassCheck 782 := by decide +kernel
  have c15 : ClassCheck 783 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b49 : PLift (I 784 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 784 := by decide +kernel
  have c1 : ClassCheck 785 := by decide +kernel
  have c2 : ClassCheck 786 := by decide +kernel
  have c3 : ClassCheck 787 := by decide +kernel
  have c4 : ClassCheck 788 := by decide +kernel
  have c5 : ClassCheck 789 := by decide +kernel
  have c6 : ClassCheck 790 := by decide +kernel
  have c7 : ClassCheck 791 := by decide +kernel
  have c8 : ClassCheck 792 := by decide +kernel
  have c9 : ClassCheck 793 := by decide +kernel
  have c10 : ClassCheck 794 := by decide +kernel
  have c11 : ClassCheck 795 := by decide +kernel
  have c12 : ClassCheck 796 := by decide +kernel
  have c13 : ClassCheck 797 := by decide +kernel
  have c14 : ClassCheck 798 := by decide +kernel
  have c15 : ClassCheck 799 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b50 : PLift (I 800 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 800 := by decide +kernel
  have c1 : ClassCheck 801 := by decide +kernel
  have c2 : ClassCheck 802 := by decide +kernel
  have c3 : ClassCheck 803 := by decide +kernel
  have c4 : ClassCheck 804 := by decide +kernel
  have c5 : ClassCheck 805 := by decide +kernel
  have c6 : ClassCheck 806 := by decide +kernel
  have c7 : ClassCheck 807 := by decide +kernel
  have c8 : ClassCheck 808 := by decide +kernel
  have c9 : ClassCheck 809 := by decide +kernel
  have c10 : ClassCheck 810 := by decide +kernel
  have c11 : ClassCheck 811 := by decide +kernel
  have c12 : ClassCheck 812 := by decide +kernel
  have c13 : ClassCheck 813 := by decide +kernel
  have c14 : ClassCheck 814 := by decide +kernel
  have c15 : ClassCheck 815 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b51 : PLift (I 816 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 816 := by decide +kernel
  have c1 : ClassCheck 817 := by decide +kernel
  have c2 : ClassCheck 818 := by decide +kernel
  have c3 : ClassCheck 819 := by decide +kernel
  have c4 : ClassCheck 820 := by decide +kernel
  have c5 : ClassCheck 821 := by decide +kernel
  have c6 : ClassCheck 822 := by decide +kernel
  have c7 : ClassCheck 823 := by decide +kernel
  have c8 : ClassCheck 824 := by decide +kernel
  have c9 : ClassCheck 825 := by decide +kernel
  have c10 : ClassCheck 826 := by decide +kernel
  have c11 : ClassCheck 827 := by decide +kernel
  have c12 : ClassCheck 828 := by decide +kernel
  have c13 : ClassCheck 829 := by decide +kernel
  have c14 : ClassCheck 830 := by decide +kernel
  have c15 : ClassCheck 831 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b52 : PLift (I 832 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 832 := by decide +kernel
  have c1 : ClassCheck 833 := by decide +kernel
  have c2 : ClassCheck 834 := by decide +kernel
  have c3 : ClassCheck 835 := by decide +kernel
  have c4 : ClassCheck 836 := by decide +kernel
  have c5 : ClassCheck 837 := by decide +kernel
  have c6 : ClassCheck 838 := by decide +kernel
  have c7 : ClassCheck 839 := by decide +kernel
  have c8 : ClassCheck 840 := by decide +kernel
  have c9 : ClassCheck 841 := by decide +kernel
  have c10 : ClassCheck 842 := by decide +kernel
  have c11 : ClassCheck 843 := by decide +kernel
  have c12 : ClassCheck 844 := by decide +kernel
  have c13 : ClassCheck 845 := by decide +kernel
  have c14 : ClassCheck 846 := by decide +kernel
  have c15 : ClassCheck 847 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b53 : PLift (I 848 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 848 := by decide +kernel
  have c1 : ClassCheck 849 := by decide +kernel
  have c2 : ClassCheck 850 := by decide +kernel
  have c3 : ClassCheck 851 := by decide +kernel
  have c4 : ClassCheck 852 := by decide +kernel
  have c5 : ClassCheck 853 := by decide +kernel
  have c6 : ClassCheck 854 := by decide +kernel
  have c7 : ClassCheck 855 := by decide +kernel
  have c8 : ClassCheck 856 := by decide +kernel
  have c9 : ClassCheck 857 := by decide +kernel
  have c10 : ClassCheck 858 := by decide +kernel
  have c11 : ClassCheck 859 := by decide +kernel
  have c12 : ClassCheck 860 := by decide +kernel
  have c13 : ClassCheck 861 := by decide +kernel
  have c14 : ClassCheck 862 := by decide +kernel
  have c15 : ClassCheck 863 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b54 : PLift (I 864 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 864 := by decide +kernel
  have c1 : ClassCheck 865 := by decide +kernel
  have c2 : ClassCheck 866 := by decide +kernel
  have c3 : ClassCheck 867 := by decide +kernel
  have c4 : ClassCheck 868 := by decide +kernel
  have c5 : ClassCheck 869 := by decide +kernel
  have c6 : ClassCheck 870 := by decide +kernel
  have c7 : ClassCheck 871 := by decide +kernel
  have c8 : ClassCheck 872 := by decide +kernel
  have c9 : ClassCheck 873 := by decide +kernel
  have c10 : ClassCheck 874 := by decide +kernel
  have c11 : ClassCheck 875 := by decide +kernel
  have c12 : ClassCheck 876 := by decide +kernel
  have c13 : ClassCheck 877 := by decide +kernel
  have c14 : ClassCheck 878 := by decide +kernel
  have c15 : ClassCheck 879 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b55 : PLift (I 880 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 880 := by decide +kernel
  have c1 : ClassCheck 881 := by decide +kernel
  have c2 : ClassCheck 882 := by decide +kernel
  have c3 : ClassCheck 883 := by decide +kernel
  have c4 : ClassCheck 884 := by decide +kernel
  have c5 : ClassCheck 885 := by decide +kernel
  have c6 : ClassCheck 886 := by decide +kernel
  have c7 : ClassCheck 887 := by decide +kernel
  have c8 : ClassCheck 888 := by decide +kernel
  have c9 : ClassCheck 889 := by decide +kernel
  have c10 : ClassCheck 890 := by decide +kernel
  have c11 : ClassCheck 891 := by decide +kernel
  have c12 : ClassCheck 892 := by decide +kernel
  have c13 : ClassCheck 893 := by decide +kernel
  have c14 : ClassCheck 894 := by decide +kernel
  have c15 : ClassCheck 895 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b56 : PLift (I 896 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 896 := by decide +kernel
  have c1 : ClassCheck 897 := by decide +kernel
  have c2 : ClassCheck 898 := by decide +kernel
  have c3 : ClassCheck 899 := by decide +kernel
  have c4 : ClassCheck 900 := by decide +kernel
  have c5 : ClassCheck 901 := by decide +kernel
  have c6 : ClassCheck 902 := by decide +kernel
  have c7 : ClassCheck 903 := by decide +kernel
  have c8 : ClassCheck 904 := by decide +kernel
  have c9 : ClassCheck 905 := by decide +kernel
  have c10 : ClassCheck 906 := by decide +kernel
  have c11 : ClassCheck 907 := by decide +kernel
  have c12 : ClassCheck 908 := by decide +kernel
  have c13 : ClassCheck 909 := by decide +kernel
  have c14 : ClassCheck 910 := by decide +kernel
  have c15 : ClassCheck 911 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b57 : PLift (I 912 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 912 := by decide +kernel
  have c1 : ClassCheck 913 := by decide +kernel
  have c2 : ClassCheck 914 := by decide +kernel
  have c3 : ClassCheck 915 := by decide +kernel
  have c4 : ClassCheck 916 := by decide +kernel
  have c5 : ClassCheck 917 := by decide +kernel
  have c6 : ClassCheck 918 := by decide +kernel
  have c7 : ClassCheck 919 := by decide +kernel
  have c8 : ClassCheck 920 := by decide +kernel
  have c9 : ClassCheck 921 := by decide +kernel
  have c10 : ClassCheck 922 := by decide +kernel
  have c11 : ClassCheck 923 := by decide +kernel
  have c12 : ClassCheck 924 := by decide +kernel
  have c13 : ClassCheck 925 := by decide +kernel
  have c14 : ClassCheck 926 := by decide +kernel
  have c15 : ClassCheck 927 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b58 : PLift (I 928 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 928 := by decide +kernel
  have c1 : ClassCheck 929 := by decide +kernel
  have c2 : ClassCheck 930 := by decide +kernel
  have c3 : ClassCheck 931 := by decide +kernel
  have c4 : ClassCheck 932 := by decide +kernel
  have c5 : ClassCheck 933 := by decide +kernel
  have c6 : ClassCheck 934 := by decide +kernel
  have c7 : ClassCheck 935 := by decide +kernel
  have c8 : ClassCheck 936 := by decide +kernel
  have c9 : ClassCheck 937 := by decide +kernel
  have c10 : ClassCheck 938 := by decide +kernel
  have c11 : ClassCheck 939 := by decide +kernel
  have c12 : ClassCheck 940 := by decide +kernel
  have c13 : ClassCheck 941 := by decide +kernel
  have c14 : ClassCheck 942 := by decide +kernel
  have c15 : ClassCheck 943 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b59 : PLift (I 944 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 944 := by decide +kernel
  have c1 : ClassCheck 945 := by decide +kernel
  have c2 : ClassCheck 946 := by decide +kernel
  have c3 : ClassCheck 947 := by decide +kernel
  have c4 : ClassCheck 948 := by decide +kernel
  have c5 : ClassCheck 949 := by decide +kernel
  have c6 : ClassCheck 950 := by decide +kernel
  have c7 : ClassCheck 951 := by decide +kernel
  have c8 : ClassCheck 952 := by decide +kernel
  have c9 : ClassCheck 953 := by decide +kernel
  have c10 : ClassCheck 954 := by decide +kernel
  have c11 : ClassCheck 955 := by decide +kernel
  have c12 : ClassCheck 956 := by decide +kernel
  have c13 : ClassCheck 957 := by decide +kernel
  have c14 : ClassCheck 958 := by decide +kernel
  have c15 : ClassCheck 959 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b60 : PLift (I 960 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 960 := by decide +kernel
  have c1 : ClassCheck 961 := by decide +kernel
  have c2 : ClassCheck 962 := by decide +kernel
  have c3 : ClassCheck 963 := by decide +kernel
  have c4 : ClassCheck 964 := by decide +kernel
  have c5 : ClassCheck 965 := by decide +kernel
  have c6 : ClassCheck 966 := by decide +kernel
  have c7 : ClassCheck 967 := by decide +kernel
  have c8 : ClassCheck 968 := by decide +kernel
  have c9 : ClassCheck 969 := by decide +kernel
  have c10 : ClassCheck 970 := by decide +kernel
  have c11 : ClassCheck 971 := by decide +kernel
  have c12 : ClassCheck 972 := by decide +kernel
  have c13 : ClassCheck 973 := by decide +kernel
  have c14 : ClassCheck 974 := by decide +kernel
  have c15 : ClassCheck 975 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b61 : PLift (I 976 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 976 := by decide +kernel
  have c1 : ClassCheck 977 := by decide +kernel
  have c2 : ClassCheck 978 := by decide +kernel
  have c3 : ClassCheck 979 := by decide +kernel
  have c4 : ClassCheck 980 := by decide +kernel
  have c5 : ClassCheck 981 := by decide +kernel
  have c6 : ClassCheck 982 := by decide +kernel
  have c7 : ClassCheck 983 := by decide +kernel
  have c8 : ClassCheck 984 := by decide +kernel
  have c9 : ClassCheck 985 := by decide +kernel
  have c10 : ClassCheck 986 := by decide +kernel
  have c11 : ClassCheck 987 := by decide +kernel
  have c12 : ClassCheck 988 := by decide +kernel
  have c13 : ClassCheck 989 := by decide +kernel
  have c14 : ClassCheck 990 := by decide +kernel
  have c15 : ClassCheck 991 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b62 : PLift (I 992 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 992 := by decide +kernel
  have c1 : ClassCheck 993 := by decide +kernel
  have c2 : ClassCheck 994 := by decide +kernel
  have c3 : ClassCheck 995 := by decide +kernel
  have c4 : ClassCheck 996 := by decide +kernel
  have c5 : ClassCheck 997 := by decide +kernel
  have c6 : ClassCheck 998 := by decide +kernel
  have c7 : ClassCheck 999 := by decide +kernel
  have c8 : ClassCheck 1000 := by decide +kernel
  have c9 : ClassCheck 1001 := by decide +kernel
  have c10 : ClassCheck 1002 := by decide +kernel
  have c11 : ClassCheck 1003 := by decide +kernel
  have c12 : ClassCheck 1004 := by decide +kernel
  have c13 : ClassCheck 1005 := by decide +kernel
  have c14 : ClassCheck 1006 := by decide +kernel
  have c15 : ClassCheck 1007 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b63 : PLift (I 1008 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1008 := by decide +kernel
  have c1 : ClassCheck 1009 := by decide +kernel
  have c2 : ClassCheck 1010 := by decide +kernel
  have c3 : ClassCheck 1011 := by decide +kernel
  have c4 : ClassCheck 1012 := by decide +kernel
  have c5 : ClassCheck 1013 := by decide +kernel
  have c6 : ClassCheck 1014 := by decide +kernel
  have c7 : ClassCheck 1015 := by decide +kernel
  have c8 : ClassCheck 1016 := by decide +kernel
  have c9 : ClassCheck 1017 := by decide +kernel
  have c10 : ClassCheck 1018 := by decide +kernel
  have c11 : ClassCheck 1019 := by decide +kernel
  have c12 : ClassCheck 1020 := by decide +kernel
  have c13 : ClassCheck 1021 := by decide +kernel
  have c14 : ClassCheck 1022 := by decide +kernel
  have c15 : ClassCheck 1023 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b64 : PLift (I 1024 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1024 := by decide +kernel
  have c1 : ClassCheck 1025 := by decide +kernel
  have c2 : ClassCheck 1026 := by decide +kernel
  have c3 : ClassCheck 1027 := by decide +kernel
  have c4 : ClassCheck 1028 := by decide +kernel
  have c5 : ClassCheck 1029 := by decide +kernel
  have c6 : ClassCheck 1030 := by decide +kernel
  have c7 : ClassCheck 1031 := by decide +kernel
  have c8 : ClassCheck 1032 := by decide +kernel
  have c9 : ClassCheck 1033 := by decide +kernel
  have c10 : ClassCheck 1034 := by decide +kernel
  have c11 : ClassCheck 1035 := by decide +kernel
  have c12 : ClassCheck 1036 := by decide +kernel
  have c13 : ClassCheck 1037 := by decide +kernel
  have c14 : ClassCheck 1038 := by decide +kernel
  have c15 : ClassCheck 1039 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b65 : PLift (I 1040 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1040 := by decide +kernel
  have c1 : ClassCheck 1041 := by decide +kernel
  have c2 : ClassCheck 1042 := by decide +kernel
  have c3 : ClassCheck 1043 := by decide +kernel
  have c4 : ClassCheck 1044 := by decide +kernel
  have c5 : ClassCheck 1045 := by decide +kernel
  have c6 : ClassCheck 1046 := by decide +kernel
  have c7 : ClassCheck 1047 := by decide +kernel
  have c8 : ClassCheck 1048 := by decide +kernel
  have c9 : ClassCheck 1049 := by decide +kernel
  have c10 : ClassCheck 1050 := by decide +kernel
  have c11 : ClassCheck 1051 := by decide +kernel
  have c12 : ClassCheck 1052 := by decide +kernel
  have c13 : ClassCheck 1053 := by decide +kernel
  have c14 : ClassCheck 1054 := by decide +kernel
  have c15 : ClassCheck 1055 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b66 : PLift (I 1056 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1056 := by decide +kernel
  have c1 : ClassCheck 1057 := by decide +kernel
  have c2 : ClassCheck 1058 := by decide +kernel
  have c3 : ClassCheck 1059 := by decide +kernel
  have c4 : ClassCheck 1060 := by decide +kernel
  have c5 : ClassCheck 1061 := by decide +kernel
  have c6 : ClassCheck 1062 := by decide +kernel
  have c7 : ClassCheck 1063 := by decide +kernel
  have c8 : ClassCheck 1064 := by decide +kernel
  have c9 : ClassCheck 1065 := by decide +kernel
  have c10 : ClassCheck 1066 := by decide +kernel
  have c11 : ClassCheck 1067 := by decide +kernel
  have c12 : ClassCheck 1068 := by decide +kernel
  have c13 : ClassCheck 1069 := by decide +kernel
  have c14 : ClassCheck 1070 := by decide +kernel
  have c15 : ClassCheck 1071 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b67 : PLift (I 1072 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1072 := by decide +kernel
  have c1 : ClassCheck 1073 := by decide +kernel
  have c2 : ClassCheck 1074 := by decide +kernel
  have c3 : ClassCheck 1075 := by decide +kernel
  have c4 : ClassCheck 1076 := by decide +kernel
  have c5 : ClassCheck 1077 := by decide +kernel
  have c6 : ClassCheck 1078 := by decide +kernel
  have c7 : ClassCheck 1079 := by decide +kernel
  have c8 : ClassCheck 1080 := by decide +kernel
  have c9 : ClassCheck 1081 := by decide +kernel
  have c10 : ClassCheck 1082 := by decide +kernel
  have c11 : ClassCheck 1083 := by decide +kernel
  have c12 : ClassCheck 1084 := by decide +kernel
  have c13 : ClassCheck 1085 := by decide +kernel
  have c14 : ClassCheck 1086 := by decide +kernel
  have c15 : ClassCheck 1087 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b68 : PLift (I 1088 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1088 := by decide +kernel
  have c1 : ClassCheck 1089 := by decide +kernel
  have c2 : ClassCheck 1090 := by decide +kernel
  have c3 : ClassCheck 1091 := by decide +kernel
  have c4 : ClassCheck 1092 := by decide +kernel
  have c5 : ClassCheck 1093 := by decide +kernel
  have c6 : ClassCheck 1094 := by decide +kernel
  have c7 : ClassCheck 1095 := by decide +kernel
  have c8 : ClassCheck 1096 := by decide +kernel
  have c9 : ClassCheck 1097 := by decide +kernel
  have c10 : ClassCheck 1098 := by decide +kernel
  have c11 : ClassCheck 1099 := by decide +kernel
  have c12 : ClassCheck 1100 := by decide +kernel
  have c13 : ClassCheck 1101 := by decide +kernel
  have c14 : ClassCheck 1102 := by decide +kernel
  have c15 : ClassCheck 1103 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b69 : PLift (I 1104 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1104 := by decide +kernel
  have c1 : ClassCheck 1105 := by decide +kernel
  have c2 : ClassCheck 1106 := by decide +kernel
  have c3 : ClassCheck 1107 := by decide +kernel
  have c4 : ClassCheck 1108 := by decide +kernel
  have c5 : ClassCheck 1109 := by decide +kernel
  have c6 : ClassCheck 1110 := by decide +kernel
  have c7 : ClassCheck 1111 := by decide +kernel
  have c8 : ClassCheck 1112 := by decide +kernel
  have c9 : ClassCheck 1113 := by decide +kernel
  have c10 : ClassCheck 1114 := by decide +kernel
  have c11 : ClassCheck 1115 := by decide +kernel
  have c12 : ClassCheck 1116 := by decide +kernel
  have c13 : ClassCheck 1117 := by decide +kernel
  have c14 : ClassCheck 1118 := by decide +kernel
  have c15 : ClassCheck 1119 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b70 : PLift (I 1120 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1120 := by decide +kernel
  have c1 : ClassCheck 1121 := by decide +kernel
  have c2 : ClassCheck 1122 := by decide +kernel
  have c3 : ClassCheck 1123 := by decide +kernel
  have c4 : ClassCheck 1124 := by decide +kernel
  have c5 : ClassCheck 1125 := by decide +kernel
  have c6 : ClassCheck 1126 := by decide +kernel
  have c7 : ClassCheck 1127 := by decide +kernel
  have c8 : ClassCheck 1128 := by decide +kernel
  have c9 : ClassCheck 1129 := by decide +kernel
  have c10 : ClassCheck 1130 := by decide +kernel
  have c11 : ClassCheck 1131 := by decide +kernel
  have c12 : ClassCheck 1132 := by decide +kernel
  have c13 : ClassCheck 1133 := by decide +kernel
  have c14 : ClassCheck 1134 := by decide +kernel
  have c15 : ClassCheck 1135 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b71 : PLift (I 1136 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1136 := by decide +kernel
  have c1 : ClassCheck 1137 := by decide +kernel
  have c2 : ClassCheck 1138 := by decide +kernel
  have c3 : ClassCheck 1139 := by decide +kernel
  have c4 : ClassCheck 1140 := by decide +kernel
  have c5 : ClassCheck 1141 := by decide +kernel
  have c6 : ClassCheck 1142 := by decide +kernel
  have c7 : ClassCheck 1143 := by decide +kernel
  have c8 : ClassCheck 1144 := by decide +kernel
  have c9 : ClassCheck 1145 := by decide +kernel
  have c10 : ClassCheck 1146 := by decide +kernel
  have c11 : ClassCheck 1147 := by decide +kernel
  have c12 : ClassCheck 1148 := by decide +kernel
  have c13 : ClassCheck 1149 := by decide +kernel
  have c14 : ClassCheck 1150 := by decide +kernel
  have c15 : ClassCheck 1151 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b72 : PLift (I 1152 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1152 := by decide +kernel
  have c1 : ClassCheck 1153 := by decide +kernel
  have c2 : ClassCheck 1154 := by decide +kernel
  have c3 : ClassCheck 1155 := by decide +kernel
  have c4 : ClassCheck 1156 := by decide +kernel
  have c5 : ClassCheck 1157 := by decide +kernel
  have c6 : ClassCheck 1158 := by decide +kernel
  have c7 : ClassCheck 1159 := by decide +kernel
  have c8 : ClassCheck 1160 := by decide +kernel
  have c9 : ClassCheck 1161 := by decide +kernel
  have c10 : ClassCheck 1162 := by decide +kernel
  have c11 : ClassCheck 1163 := by decide +kernel
  have c12 : ClassCheck 1164 := by decide +kernel
  have c13 : ClassCheck 1165 := by decide +kernel
  have c14 : ClassCheck 1166 := by decide +kernel
  have c15 : ClassCheck 1167 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b73 : PLift (I 1168 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1168 := by decide +kernel
  have c1 : ClassCheck 1169 := by decide +kernel
  have c2 : ClassCheck 1170 := by decide +kernel
  have c3 : ClassCheck 1171 := by decide +kernel
  have c4 : ClassCheck 1172 := by decide +kernel
  have c5 : ClassCheck 1173 := by decide +kernel
  have c6 : ClassCheck 1174 := by decide +kernel
  have c7 : ClassCheck 1175 := by decide +kernel
  have c8 : ClassCheck 1176 := by decide +kernel
  have c9 : ClassCheck 1177 := by decide +kernel
  have c10 : ClassCheck 1178 := by decide +kernel
  have c11 : ClassCheck 1179 := by decide +kernel
  have c12 : ClassCheck 1180 := by decide +kernel
  have c13 : ClassCheck 1181 := by decide +kernel
  have c14 : ClassCheck 1182 := by decide +kernel
  have c15 : ClassCheck 1183 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b74 : PLift (I 1184 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1184 := by decide +kernel
  have c1 : ClassCheck 1185 := by decide +kernel
  have c2 : ClassCheck 1186 := by decide +kernel
  have c3 : ClassCheck 1187 := by decide +kernel
  have c4 : ClassCheck 1188 := by decide +kernel
  have c5 : ClassCheck 1189 := by decide +kernel
  have c6 : ClassCheck 1190 := by decide +kernel
  have c7 : ClassCheck 1191 := by decide +kernel
  have c8 : ClassCheck 1192 := by decide +kernel
  have c9 : ClassCheck 1193 := by decide +kernel
  have c10 : ClassCheck 1194 := by decide +kernel
  have c11 : ClassCheck 1195 := by decide +kernel
  have c12 : ClassCheck 1196 := by decide +kernel
  have c13 : ClassCheck 1197 := by decide +kernel
  have c14 : ClassCheck 1198 := by decide +kernel
  have c15 : ClassCheck 1199 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b75 : PLift (I 1200 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1200 := by decide +kernel
  have c1 : ClassCheck 1201 := by decide +kernel
  have c2 : ClassCheck 1202 := by decide +kernel
  have c3 : ClassCheck 1203 := by decide +kernel
  have c4 : ClassCheck 1204 := by decide +kernel
  have c5 : ClassCheck 1205 := by decide +kernel
  have c6 : ClassCheck 1206 := by decide +kernel
  have c7 : ClassCheck 1207 := by decide +kernel
  have c8 : ClassCheck 1208 := by decide +kernel
  have c9 : ClassCheck 1209 := by decide +kernel
  have c10 : ClassCheck 1210 := by decide +kernel
  have c11 : ClassCheck 1211 := by decide +kernel
  have c12 : ClassCheck 1212 := by decide +kernel
  have c13 : ClassCheck 1213 := by decide +kernel
  have c14 : ClassCheck 1214 := by decide +kernel
  have c15 : ClassCheck 1215 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b76 : PLift (I 1216 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1216 := by decide +kernel
  have c1 : ClassCheck 1217 := by decide +kernel
  have c2 : ClassCheck 1218 := by decide +kernel
  have c3 : ClassCheck 1219 := by decide +kernel
  have c4 : ClassCheck 1220 := by decide +kernel
  have c5 : ClassCheck 1221 := by decide +kernel
  have c6 : ClassCheck 1222 := by decide +kernel
  have c7 : ClassCheck 1223 := by decide +kernel
  have c8 : ClassCheck 1224 := by decide +kernel
  have c9 : ClassCheck 1225 := by decide +kernel
  have c10 : ClassCheck 1226 := by decide +kernel
  have c11 : ClassCheck 1227 := by decide +kernel
  have c12 : ClassCheck 1228 := by decide +kernel
  have c13 : ClassCheck 1229 := by decide +kernel
  have c14 : ClassCheck 1230 := by decide +kernel
  have c15 : ClassCheck 1231 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b77 : PLift (I 1232 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1232 := by decide +kernel
  have c1 : ClassCheck 1233 := by decide +kernel
  have c2 : ClassCheck 1234 := by decide +kernel
  have c3 : ClassCheck 1235 := by decide +kernel
  have c4 : ClassCheck 1236 := by decide +kernel
  have c5 : ClassCheck 1237 := by decide +kernel
  have c6 : ClassCheck 1238 := by decide +kernel
  have c7 : ClassCheck 1239 := by decide +kernel
  have c8 : ClassCheck 1240 := by decide +kernel
  have c9 : ClassCheck 1241 := by decide +kernel
  have c10 : ClassCheck 1242 := by decide +kernel
  have c11 : ClassCheck 1243 := by decide +kernel
  have c12 : ClassCheck 1244 := by decide +kernel
  have c13 : ClassCheck 1245 := by decide +kernel
  have c14 : ClassCheck 1246 := by decide +kernel
  have c15 : ClassCheck 1247 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b78 : PLift (I 1248 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1248 := by decide +kernel
  have c1 : ClassCheck 1249 := by decide +kernel
  have c2 : ClassCheck 1250 := by decide +kernel
  have c3 : ClassCheck 1251 := by decide +kernel
  have c4 : ClassCheck 1252 := by decide +kernel
  have c5 : ClassCheck 1253 := by decide +kernel
  have c6 : ClassCheck 1254 := by decide +kernel
  have c7 : ClassCheck 1255 := by decide +kernel
  have c8 : ClassCheck 1256 := by decide +kernel
  have c9 : ClassCheck 1257 := by decide +kernel
  have c10 : ClassCheck 1258 := by decide +kernel
  have c11 : ClassCheck 1259 := by decide +kernel
  have c12 : ClassCheck 1260 := by decide +kernel
  have c13 : ClassCheck 1261 := by decide +kernel
  have c14 : ClassCheck 1262 := by decide +kernel
  have c15 : ClassCheck 1263 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b79 : PLift (I 1264 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1264 := by decide +kernel
  have c1 : ClassCheck 1265 := by decide +kernel
  have c2 : ClassCheck 1266 := by decide +kernel
  have c3 : ClassCheck 1267 := by decide +kernel
  have c4 : ClassCheck 1268 := by decide +kernel
  have c5 : ClassCheck 1269 := by decide +kernel
  have c6 : ClassCheck 1270 := by decide +kernel
  have c7 : ClassCheck 1271 := by decide +kernel
  have c8 : ClassCheck 1272 := by decide +kernel
  have c9 : ClassCheck 1273 := by decide +kernel
  have c10 : ClassCheck 1274 := by decide +kernel
  have c11 : ClassCheck 1275 := by decide +kernel
  have c12 : ClassCheck 1276 := by decide +kernel
  have c13 : ClassCheck 1277 := by decide +kernel
  have c14 : ClassCheck 1278 := by decide +kernel
  have c15 : ClassCheck 1279 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b80 : PLift (I 1280 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1280 := by decide +kernel
  have c1 : ClassCheck 1281 := by decide +kernel
  have c2 : ClassCheck 1282 := by decide +kernel
  have c3 : ClassCheck 1283 := by decide +kernel
  have c4 : ClassCheck 1284 := by decide +kernel
  have c5 : ClassCheck 1285 := by decide +kernel
  have c6 : ClassCheck 1286 := by decide +kernel
  have c7 : ClassCheck 1287 := by decide +kernel
  have c8 : ClassCheck 1288 := by decide +kernel
  have c9 : ClassCheck 1289 := by decide +kernel
  have c10 : ClassCheck 1290 := by decide +kernel
  have c11 : ClassCheck 1291 := by decide +kernel
  have c12 : ClassCheck 1292 := by decide +kernel
  have c13 : ClassCheck 1293 := by decide +kernel
  have c14 : ClassCheck 1294 := by decide +kernel
  have c15 : ClassCheck 1295 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b81 : PLift (I 1296 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1296 := by decide +kernel
  have c1 : ClassCheck 1297 := by decide +kernel
  have c2 : ClassCheck 1298 := by decide +kernel
  have c3 : ClassCheck 1299 := by decide +kernel
  have c4 : ClassCheck 1300 := by decide +kernel
  have c5 : ClassCheck 1301 := by decide +kernel
  have c6 : ClassCheck 1302 := by decide +kernel
  have c7 : ClassCheck 1303 := by decide +kernel
  have c8 : ClassCheck 1304 := by decide +kernel
  have c9 : ClassCheck 1305 := by decide +kernel
  have c10 : ClassCheck 1306 := by decide +kernel
  have c11 : ClassCheck 1307 := by decide +kernel
  have c12 : ClassCheck 1308 := by decide +kernel
  have c13 : ClassCheck 1309 := by decide +kernel
  have c14 : ClassCheck 1310 := by decide +kernel
  have c15 : ClassCheck 1311 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b82 : PLift (I 1312 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1312 := by decide +kernel
  have c1 : ClassCheck 1313 := by decide +kernel
  have c2 : ClassCheck 1314 := by decide +kernel
  have c3 : ClassCheck 1315 := by decide +kernel
  have c4 : ClassCheck 1316 := by decide +kernel
  have c5 : ClassCheck 1317 := by decide +kernel
  have c6 : ClassCheck 1318 := by decide +kernel
  have c7 : ClassCheck 1319 := by decide +kernel
  have c8 : ClassCheck 1320 := by decide +kernel
  have c9 : ClassCheck 1321 := by decide +kernel
  have c10 : ClassCheck 1322 := by decide +kernel
  have c11 : ClassCheck 1323 := by decide +kernel
  have c12 : ClassCheck 1324 := by decide +kernel
  have c13 : ClassCheck 1325 := by decide +kernel
  have c14 : ClassCheck 1326 := by decide +kernel
  have c15 : ClassCheck 1327 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b83 : PLift (I 1328 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1328 := by decide +kernel
  have c1 : ClassCheck 1329 := by decide +kernel
  have c2 : ClassCheck 1330 := by decide +kernel
  have c3 : ClassCheck 1331 := by decide +kernel
  have c4 : ClassCheck 1332 := by decide +kernel
  have c5 : ClassCheck 1333 := by decide +kernel
  have c6 : ClassCheck 1334 := by decide +kernel
  have c7 : ClassCheck 1335 := by decide +kernel
  have c8 : ClassCheck 1336 := by decide +kernel
  have c9 : ClassCheck 1337 := by decide +kernel
  have c10 : ClassCheck 1338 := by decide +kernel
  have c11 : ClassCheck 1339 := by decide +kernel
  have c12 : ClassCheck 1340 := by decide +kernel
  have c13 : ClassCheck 1341 := by decide +kernel
  have c14 : ClassCheck 1342 := by decide +kernel
  have c15 : ClassCheck 1343 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b84 : PLift (I 1344 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1344 := by decide +kernel
  have c1 : ClassCheck 1345 := by decide +kernel
  have c2 : ClassCheck 1346 := by decide +kernel
  have c3 : ClassCheck 1347 := by decide +kernel
  have c4 : ClassCheck 1348 := by decide +kernel
  have c5 : ClassCheck 1349 := by decide +kernel
  have c6 : ClassCheck 1350 := by decide +kernel
  have c7 : ClassCheck 1351 := by decide +kernel
  have c8 : ClassCheck 1352 := by decide +kernel
  have c9 : ClassCheck 1353 := by decide +kernel
  have c10 : ClassCheck 1354 := by decide +kernel
  have c11 : ClassCheck 1355 := by decide +kernel
  have c12 : ClassCheck 1356 := by decide +kernel
  have c13 : ClassCheck 1357 := by decide +kernel
  have c14 : ClassCheck 1358 := by decide +kernel
  have c15 : ClassCheck 1359 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b85 : PLift (I 1360 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1360 := by decide +kernel
  have c1 : ClassCheck 1361 := by decide +kernel
  have c2 : ClassCheck 1362 := by decide +kernel
  have c3 : ClassCheck 1363 := by decide +kernel
  have c4 : ClassCheck 1364 := by decide +kernel
  have c5 : ClassCheck 1365 := by decide +kernel
  have c6 : ClassCheck 1366 := by decide +kernel
  have c7 : ClassCheck 1367 := by decide +kernel
  have c8 : ClassCheck 1368 := by decide +kernel
  have c9 : ClassCheck 1369 := by decide +kernel
  have c10 : ClassCheck 1370 := by decide +kernel
  have c11 : ClassCheck 1371 := by decide +kernel
  have c12 : ClassCheck 1372 := by decide +kernel
  have c13 : ClassCheck 1373 := by decide +kernel
  have c14 : ClassCheck 1374 := by decide +kernel
  have c15 : ClassCheck 1375 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b86 : PLift (I 1376 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1376 := by decide +kernel
  have c1 : ClassCheck 1377 := by decide +kernel
  have c2 : ClassCheck 1378 := by decide +kernel
  have c3 : ClassCheck 1379 := by decide +kernel
  have c4 : ClassCheck 1380 := by decide +kernel
  have c5 : ClassCheck 1381 := by decide +kernel
  have c6 : ClassCheck 1382 := by decide +kernel
  have c7 : ClassCheck 1383 := by decide +kernel
  have c8 : ClassCheck 1384 := by decide +kernel
  have c9 : ClassCheck 1385 := by decide +kernel
  have c10 : ClassCheck 1386 := by decide +kernel
  have c11 : ClassCheck 1387 := by decide +kernel
  have c12 : ClassCheck 1388 := by decide +kernel
  have c13 : ClassCheck 1389 := by decide +kernel
  have c14 : ClassCheck 1390 := by decide +kernel
  have c15 : ClassCheck 1391 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b87 : PLift (I 1392 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1392 := by decide +kernel
  have c1 : ClassCheck 1393 := by decide +kernel
  have c2 : ClassCheck 1394 := by decide +kernel
  have c3 : ClassCheck 1395 := by decide +kernel
  have c4 : ClassCheck 1396 := by decide +kernel
  have c5 : ClassCheck 1397 := by decide +kernel
  have c6 : ClassCheck 1398 := by decide +kernel
  have c7 : ClassCheck 1399 := by decide +kernel
  have c8 : ClassCheck 1400 := by decide +kernel
  have c9 : ClassCheck 1401 := by decide +kernel
  have c10 : ClassCheck 1402 := by decide +kernel
  have c11 : ClassCheck 1403 := by decide +kernel
  have c12 : ClassCheck 1404 := by decide +kernel
  have c13 : ClassCheck 1405 := by decide +kernel
  have c14 : ClassCheck 1406 := by decide +kernel
  have c15 : ClassCheck 1407 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b88 : PLift (I 1408 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1408 := by decide +kernel
  have c1 : ClassCheck 1409 := by decide +kernel
  have c2 : ClassCheck 1410 := by decide +kernel
  have c3 : ClassCheck 1411 := by decide +kernel
  have c4 : ClassCheck 1412 := by decide +kernel
  have c5 : ClassCheck 1413 := by decide +kernel
  have c6 : ClassCheck 1414 := by decide +kernel
  have c7 : ClassCheck 1415 := by decide +kernel
  have c8 : ClassCheck 1416 := by decide +kernel
  have c9 : ClassCheck 1417 := by decide +kernel
  have c10 : ClassCheck 1418 := by decide +kernel
  have c11 : ClassCheck 1419 := by decide +kernel
  have c12 : ClassCheck 1420 := by decide +kernel
  have c13 : ClassCheck 1421 := by decide +kernel
  have c14 : ClassCheck 1422 := by decide +kernel
  have c15 : ClassCheck 1423 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b89 : PLift (I 1424 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1424 := by decide +kernel
  have c1 : ClassCheck 1425 := by decide +kernel
  have c2 : ClassCheck 1426 := by decide +kernel
  have c3 : ClassCheck 1427 := by decide +kernel
  have c4 : ClassCheck 1428 := by decide +kernel
  have c5 : ClassCheck 1429 := by decide +kernel
  have c6 : ClassCheck 1430 := by decide +kernel
  have c7 : ClassCheck 1431 := by decide +kernel
  have c8 : ClassCheck 1432 := by decide +kernel
  have c9 : ClassCheck 1433 := by decide +kernel
  have c10 : ClassCheck 1434 := by decide +kernel
  have c11 : ClassCheck 1435 := by decide +kernel
  have c12 : ClassCheck 1436 := by decide +kernel
  have c13 : ClassCheck 1437 := by decide +kernel
  have c14 : ClassCheck 1438 := by decide +kernel
  have c15 : ClassCheck 1439 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b90 : PLift (I 1440 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1440 := by decide +kernel
  have c1 : ClassCheck 1441 := by decide +kernel
  have c2 : ClassCheck 1442 := by decide +kernel
  have c3 : ClassCheck 1443 := by decide +kernel
  have c4 : ClassCheck 1444 := by decide +kernel
  have c5 : ClassCheck 1445 := by decide +kernel
  have c6 : ClassCheck 1446 := by decide +kernel
  have c7 : ClassCheck 1447 := by decide +kernel
  have c8 : ClassCheck 1448 := by decide +kernel
  have c9 : ClassCheck 1449 := by decide +kernel
  have c10 : ClassCheck 1450 := by decide +kernel
  have c11 : ClassCheck 1451 := by decide +kernel
  have c12 : ClassCheck 1452 := by decide +kernel
  have c13 : ClassCheck 1453 := by decide +kernel
  have c14 : ClassCheck 1454 := by decide +kernel
  have c15 : ClassCheck 1455 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b91 : PLift (I 1456 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1456 := by decide +kernel
  have c1 : ClassCheck 1457 := by decide +kernel
  have c2 : ClassCheck 1458 := by decide +kernel
  have c3 : ClassCheck 1459 := by decide +kernel
  have c4 : ClassCheck 1460 := by decide +kernel
  have c5 : ClassCheck 1461 := by decide +kernel
  have c6 : ClassCheck 1462 := by decide +kernel
  have c7 : ClassCheck 1463 := by decide +kernel
  have c8 : ClassCheck 1464 := by decide +kernel
  have c9 : ClassCheck 1465 := by decide +kernel
  have c10 : ClassCheck 1466 := by decide +kernel
  have c11 : ClassCheck 1467 := by decide +kernel
  have c12 : ClassCheck 1468 := by decide +kernel
  have c13 : ClassCheck 1469 := by decide +kernel
  have c14 : ClassCheck 1470 := by decide +kernel
  have c15 : ClassCheck 1471 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b92 : PLift (I 1472 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1472 := by decide +kernel
  have c1 : ClassCheck 1473 := by decide +kernel
  have c2 : ClassCheck 1474 := by decide +kernel
  have c3 : ClassCheck 1475 := by decide +kernel
  have c4 : ClassCheck 1476 := by decide +kernel
  have c5 : ClassCheck 1477 := by decide +kernel
  have c6 : ClassCheck 1478 := by decide +kernel
  have c7 : ClassCheck 1479 := by decide +kernel
  have c8 : ClassCheck 1480 := by decide +kernel
  have c9 : ClassCheck 1481 := by decide +kernel
  have c10 : ClassCheck 1482 := by decide +kernel
  have c11 : ClassCheck 1483 := by decide +kernel
  have c12 : ClassCheck 1484 := by decide +kernel
  have c13 : ClassCheck 1485 := by decide +kernel
  have c14 : ClassCheck 1486 := by decide +kernel
  have c15 : ClassCheck 1487 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b93 : PLift (I 1488 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1488 := by decide +kernel
  have c1 : ClassCheck 1489 := by decide +kernel
  have c2 : ClassCheck 1490 := by decide +kernel
  have c3 : ClassCheck 1491 := by decide +kernel
  have c4 : ClassCheck 1492 := by decide +kernel
  have c5 : ClassCheck 1493 := by decide +kernel
  have c6 : ClassCheck 1494 := by decide +kernel
  have c7 : ClassCheck 1495 := by decide +kernel
  have c8 : ClassCheck 1496 := by decide +kernel
  have c9 : ClassCheck 1497 := by decide +kernel
  have c10 : ClassCheck 1498 := by decide +kernel
  have c11 : ClassCheck 1499 := by decide +kernel
  have c12 : ClassCheck 1500 := by decide +kernel
  have c13 : ClassCheck 1501 := by decide +kernel
  have c14 : ClassCheck 1502 := by decide +kernel
  have c15 : ClassCheck 1503 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b94 : PLift (I 1504 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1504 := by decide +kernel
  have c1 : ClassCheck 1505 := by decide +kernel
  have c2 : ClassCheck 1506 := by decide +kernel
  have c3 : ClassCheck 1507 := by decide +kernel
  have c4 : ClassCheck 1508 := by decide +kernel
  have c5 : ClassCheck 1509 := by decide +kernel
  have c6 : ClassCheck 1510 := by decide +kernel
  have c7 : ClassCheck 1511 := by decide +kernel
  have c8 : ClassCheck 1512 := by decide +kernel
  have c9 : ClassCheck 1513 := by decide +kernel
  have c10 : ClassCheck 1514 := by decide +kernel
  have c11 : ClassCheck 1515 := by decide +kernel
  have c12 : ClassCheck 1516 := by decide +kernel
  have c13 : ClassCheck 1517 := by decide +kernel
  have c14 : ClassCheck 1518 := by decide +kernel
  have c15 : ClassCheck 1519 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b95 : PLift (I 1520 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1520 := by decide +kernel
  have c1 : ClassCheck 1521 := by decide +kernel
  have c2 : ClassCheck 1522 := by decide +kernel
  have c3 : ClassCheck 1523 := by decide +kernel
  have c4 : ClassCheck 1524 := by decide +kernel
  have c5 : ClassCheck 1525 := by decide +kernel
  have c6 : ClassCheck 1526 := by decide +kernel
  have c7 : ClassCheck 1527 := by decide +kernel
  have c8 : ClassCheck 1528 := by decide +kernel
  have c9 : ClassCheck 1529 := by decide +kernel
  have c10 : ClassCheck 1530 := by decide +kernel
  have c11 : ClassCheck 1531 := by decide +kernel
  have c12 : ClassCheck 1532 := by decide +kernel
  have c13 : ClassCheck 1533 := by decide +kernel
  have c14 : ClassCheck 1534 := by decide +kernel
  have c15 : ClassCheck 1535 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b96 : PLift (I 1536 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1536 := by decide +kernel
  have c1 : ClassCheck 1537 := by decide +kernel
  have c2 : ClassCheck 1538 := by decide +kernel
  have c3 : ClassCheck 1539 := by decide +kernel
  have c4 : ClassCheck 1540 := by decide +kernel
  have c5 : ClassCheck 1541 := by decide +kernel
  have c6 : ClassCheck 1542 := by decide +kernel
  have c7 : ClassCheck 1543 := by decide +kernel
  have c8 : ClassCheck 1544 := by decide +kernel
  have c9 : ClassCheck 1545 := by decide +kernel
  have c10 : ClassCheck 1546 := by decide +kernel
  have c11 : ClassCheck 1547 := by decide +kernel
  have c12 : ClassCheck 1548 := by decide +kernel
  have c13 : ClassCheck 1549 := by decide +kernel
  have c14 : ClassCheck 1550 := by decide +kernel
  have c15 : ClassCheck 1551 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b97 : PLift (I 1552 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1552 := by decide +kernel
  have c1 : ClassCheck 1553 := by decide +kernel
  have c2 : ClassCheck 1554 := by decide +kernel
  have c3 : ClassCheck 1555 := by decide +kernel
  have c4 : ClassCheck 1556 := by decide +kernel
  have c5 : ClassCheck 1557 := by decide +kernel
  have c6 : ClassCheck 1558 := by decide +kernel
  have c7 : ClassCheck 1559 := by decide +kernel
  have c8 : ClassCheck 1560 := by decide +kernel
  have c9 : ClassCheck 1561 := by decide +kernel
  have c10 : ClassCheck 1562 := by decide +kernel
  have c11 : ClassCheck 1563 := by decide +kernel
  have c12 : ClassCheck 1564 := by decide +kernel
  have c13 : ClassCheck 1565 := by decide +kernel
  have c14 : ClassCheck 1566 := by decide +kernel
  have c15 : ClassCheck 1567 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b98 : PLift (I 1568 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1568 := by decide +kernel
  have c1 : ClassCheck 1569 := by decide +kernel
  have c2 : ClassCheck 1570 := by decide +kernel
  have c3 : ClassCheck 1571 := by decide +kernel
  have c4 : ClassCheck 1572 := by decide +kernel
  have c5 : ClassCheck 1573 := by decide +kernel
  have c6 : ClassCheck 1574 := by decide +kernel
  have c7 : ClassCheck 1575 := by decide +kernel
  have c8 : ClassCheck 1576 := by decide +kernel
  have c9 : ClassCheck 1577 := by decide +kernel
  have c10 : ClassCheck 1578 := by decide +kernel
  have c11 : ClassCheck 1579 := by decide +kernel
  have c12 : ClassCheck 1580 := by decide +kernel
  have c13 : ClassCheck 1581 := by decide +kernel
  have c14 : ClassCheck 1582 := by decide +kernel
  have c15 : ClassCheck 1583 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b99 : PLift (I 1584 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1584 := by decide +kernel
  have c1 : ClassCheck 1585 := by decide +kernel
  have c2 : ClassCheck 1586 := by decide +kernel
  have c3 : ClassCheck 1587 := by decide +kernel
  have c4 : ClassCheck 1588 := by decide +kernel
  have c5 : ClassCheck 1589 := by decide +kernel
  have c6 : ClassCheck 1590 := by decide +kernel
  have c7 : ClassCheck 1591 := by decide +kernel
  have c8 : ClassCheck 1592 := by decide +kernel
  have c9 : ClassCheck 1593 := by decide +kernel
  have c10 : ClassCheck 1594 := by decide +kernel
  have c11 : ClassCheck 1595 := by decide +kernel
  have c12 : ClassCheck 1596 := by decide +kernel
  have c13 : ClassCheck 1597 := by decide +kernel
  have c14 : ClassCheck 1598 := by decide +kernel
  have c15 : ClassCheck 1599 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b100 : PLift (I 1600 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1600 := by decide +kernel
  have c1 : ClassCheck 1601 := by decide +kernel
  have c2 : ClassCheck 1602 := by decide +kernel
  have c3 : ClassCheck 1603 := by decide +kernel
  have c4 : ClassCheck 1604 := by decide +kernel
  have c5 : ClassCheck 1605 := by decide +kernel
  have c6 : ClassCheck 1606 := by decide +kernel
  have c7 : ClassCheck 1607 := by decide +kernel
  have c8 : ClassCheck 1608 := by decide +kernel
  have c9 : ClassCheck 1609 := by decide +kernel
  have c10 : ClassCheck 1610 := by decide +kernel
  have c11 : ClassCheck 1611 := by decide +kernel
  have c12 : ClassCheck 1612 := by decide +kernel
  have c13 : ClassCheck 1613 := by decide +kernel
  have c14 : ClassCheck 1614 := by decide +kernel
  have c15 : ClassCheck 1615 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b101 : PLift (I 1616 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1616 := by decide +kernel
  have c1 : ClassCheck 1617 := by decide +kernel
  have c2 : ClassCheck 1618 := by decide +kernel
  have c3 : ClassCheck 1619 := by decide +kernel
  have c4 : ClassCheck 1620 := by decide +kernel
  have c5 : ClassCheck 1621 := by decide +kernel
  have c6 : ClassCheck 1622 := by decide +kernel
  have c7 : ClassCheck 1623 := by decide +kernel
  have c8 : ClassCheck 1624 := by decide +kernel
  have c9 : ClassCheck 1625 := by decide +kernel
  have c10 : ClassCheck 1626 := by decide +kernel
  have c11 : ClassCheck 1627 := by decide +kernel
  have c12 : ClassCheck 1628 := by decide +kernel
  have c13 : ClassCheck 1629 := by decide +kernel
  have c14 : ClassCheck 1630 := by decide +kernel
  have c15 : ClassCheck 1631 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b102 : PLift (I 1632 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1632 := by decide +kernel
  have c1 : ClassCheck 1633 := by decide +kernel
  have c2 : ClassCheck 1634 := by decide +kernel
  have c3 : ClassCheck 1635 := by decide +kernel
  have c4 : ClassCheck 1636 := by decide +kernel
  have c5 : ClassCheck 1637 := by decide +kernel
  have c6 : ClassCheck 1638 := by decide +kernel
  have c7 : ClassCheck 1639 := by decide +kernel
  have c8 : ClassCheck 1640 := by decide +kernel
  have c9 : ClassCheck 1641 := by decide +kernel
  have c10 : ClassCheck 1642 := by decide +kernel
  have c11 : ClassCheck 1643 := by decide +kernel
  have c12 : ClassCheck 1644 := by decide +kernel
  have c13 : ClassCheck 1645 := by decide +kernel
  have c14 : ClassCheck 1646 := by decide +kernel
  have c15 : ClassCheck 1647 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b103 : PLift (I 1648 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1648 := by decide +kernel
  have c1 : ClassCheck 1649 := by decide +kernel
  have c2 : ClassCheck 1650 := by decide +kernel
  have c3 : ClassCheck 1651 := by decide +kernel
  have c4 : ClassCheck 1652 := by decide +kernel
  have c5 : ClassCheck 1653 := by decide +kernel
  have c6 : ClassCheck 1654 := by decide +kernel
  have c7 : ClassCheck 1655 := by decide +kernel
  have c8 : ClassCheck 1656 := by decide +kernel
  have c9 : ClassCheck 1657 := by decide +kernel
  have c10 : ClassCheck 1658 := by decide +kernel
  have c11 : ClassCheck 1659 := by decide +kernel
  have c12 : ClassCheck 1660 := by decide +kernel
  have c13 : ClassCheck 1661 := by decide +kernel
  have c14 : ClassCheck 1662 := by decide +kernel
  have c15 : ClassCheck 1663 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b104 : PLift (I 1664 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1664 := by decide +kernel
  have c1 : ClassCheck 1665 := by decide +kernel
  have c2 : ClassCheck 1666 := by decide +kernel
  have c3 : ClassCheck 1667 := by decide +kernel
  have c4 : ClassCheck 1668 := by decide +kernel
  have c5 : ClassCheck 1669 := by decide +kernel
  have c6 : ClassCheck 1670 := by decide +kernel
  have c7 : ClassCheck 1671 := by decide +kernel
  have c8 : ClassCheck 1672 := by decide +kernel
  have c9 : ClassCheck 1673 := by decide +kernel
  have c10 : ClassCheck 1674 := by decide +kernel
  have c11 : ClassCheck 1675 := by decide +kernel
  have c12 : ClassCheck 1676 := by decide +kernel
  have c13 : ClassCheck 1677 := by decide +kernel
  have c14 : ClassCheck 1678 := by decide +kernel
  have c15 : ClassCheck 1679 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b105 : PLift (I 1680 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1680 := by decide +kernel
  have c1 : ClassCheck 1681 := by decide +kernel
  have c2 : ClassCheck 1682 := by decide +kernel
  have c3 : ClassCheck 1683 := by decide +kernel
  have c4 : ClassCheck 1684 := by decide +kernel
  have c5 : ClassCheck 1685 := by decide +kernel
  have c6 : ClassCheck 1686 := by decide +kernel
  have c7 : ClassCheck 1687 := by decide +kernel
  have c8 : ClassCheck 1688 := by decide +kernel
  have c9 : ClassCheck 1689 := by decide +kernel
  have c10 : ClassCheck 1690 := by decide +kernel
  have c11 : ClassCheck 1691 := by decide +kernel
  have c12 : ClassCheck 1692 := by decide +kernel
  have c13 : ClassCheck 1693 := by decide +kernel
  have c14 : ClassCheck 1694 := by decide +kernel
  have c15 : ClassCheck 1695 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b106 : PLift (I 1696 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1696 := by decide +kernel
  have c1 : ClassCheck 1697 := by decide +kernel
  have c2 : ClassCheck 1698 := by decide +kernel
  have c3 : ClassCheck 1699 := by decide +kernel
  have c4 : ClassCheck 1700 := by decide +kernel
  have c5 : ClassCheck 1701 := by decide +kernel
  have c6 : ClassCheck 1702 := by decide +kernel
  have c7 : ClassCheck 1703 := by decide +kernel
  have c8 : ClassCheck 1704 := by decide +kernel
  have c9 : ClassCheck 1705 := by decide +kernel
  have c10 : ClassCheck 1706 := by decide +kernel
  have c11 : ClassCheck 1707 := by decide +kernel
  have c12 : ClassCheck 1708 := by decide +kernel
  have c13 : ClassCheck 1709 := by decide +kernel
  have c14 : ClassCheck 1710 := by decide +kernel
  have c15 : ClassCheck 1711 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b107 : PLift (I 1712 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1712 := by decide +kernel
  have c1 : ClassCheck 1713 := by decide +kernel
  have c2 : ClassCheck 1714 := by decide +kernel
  have c3 : ClassCheck 1715 := by decide +kernel
  have c4 : ClassCheck 1716 := by decide +kernel
  have c5 : ClassCheck 1717 := by decide +kernel
  have c6 : ClassCheck 1718 := by decide +kernel
  have c7 : ClassCheck 1719 := by decide +kernel
  have c8 : ClassCheck 1720 := by decide +kernel
  have c9 : ClassCheck 1721 := by decide +kernel
  have c10 : ClassCheck 1722 := by decide +kernel
  have c11 : ClassCheck 1723 := by decide +kernel
  have c12 : ClassCheck 1724 := by decide +kernel
  have c13 : ClassCheck 1725 := by decide +kernel
  have c14 : ClassCheck 1726 := by decide +kernel
  have c15 : ClassCheck 1727 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b108 : PLift (I 1728 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1728 := by decide +kernel
  have c1 : ClassCheck 1729 := by decide +kernel
  have c2 : ClassCheck 1730 := by decide +kernel
  have c3 : ClassCheck 1731 := by decide +kernel
  have c4 : ClassCheck 1732 := by decide +kernel
  have c5 : ClassCheck 1733 := by decide +kernel
  have c6 : ClassCheck 1734 := by decide +kernel
  have c7 : ClassCheck 1735 := by decide +kernel
  have c8 : ClassCheck 1736 := by decide +kernel
  have c9 : ClassCheck 1737 := by decide +kernel
  have c10 : ClassCheck 1738 := by decide +kernel
  have c11 : ClassCheck 1739 := by decide +kernel
  have c12 : ClassCheck 1740 := by decide +kernel
  have c13 : ClassCheck 1741 := by decide +kernel
  have c14 : ClassCheck 1742 := by decide +kernel
  have c15 : ClassCheck 1743 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b109 : PLift (I 1744 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1744 := by decide +kernel
  have c1 : ClassCheck 1745 := by decide +kernel
  have c2 : ClassCheck 1746 := by decide +kernel
  have c3 : ClassCheck 1747 := by decide +kernel
  have c4 : ClassCheck 1748 := by decide +kernel
  have c5 : ClassCheck 1749 := by decide +kernel
  have c6 : ClassCheck 1750 := by decide +kernel
  have c7 : ClassCheck 1751 := by decide +kernel
  have c8 : ClassCheck 1752 := by decide +kernel
  have c9 : ClassCheck 1753 := by decide +kernel
  have c10 : ClassCheck 1754 := by decide +kernel
  have c11 : ClassCheck 1755 := by decide +kernel
  have c12 : ClassCheck 1756 := by decide +kernel
  have c13 : ClassCheck 1757 := by decide +kernel
  have c14 : ClassCheck 1758 := by decide +kernel
  have c15 : ClassCheck 1759 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b110 : PLift (I 1760 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1760 := by decide +kernel
  have c1 : ClassCheck 1761 := by decide +kernel
  have c2 : ClassCheck 1762 := by decide +kernel
  have c3 : ClassCheck 1763 := by decide +kernel
  have c4 : ClassCheck 1764 := by decide +kernel
  have c5 : ClassCheck 1765 := by decide +kernel
  have c6 : ClassCheck 1766 := by decide +kernel
  have c7 : ClassCheck 1767 := by decide +kernel
  have c8 : ClassCheck 1768 := by decide +kernel
  have c9 : ClassCheck 1769 := by decide +kernel
  have c10 : ClassCheck 1770 := by decide +kernel
  have c11 : ClassCheck 1771 := by decide +kernel
  have c12 : ClassCheck 1772 := by decide +kernel
  have c13 : ClassCheck 1773 := by decide +kernel
  have c14 : ClassCheck 1774 := by decide +kernel
  have c15 : ClassCheck 1775 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b111 : PLift (I 1776 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1776 := by decide +kernel
  have c1 : ClassCheck 1777 := by decide +kernel
  have c2 : ClassCheck 1778 := by decide +kernel
  have c3 : ClassCheck 1779 := by decide +kernel
  have c4 : ClassCheck 1780 := by decide +kernel
  have c5 : ClassCheck 1781 := by decide +kernel
  have c6 : ClassCheck 1782 := by decide +kernel
  have c7 : ClassCheck 1783 := by decide +kernel
  have c8 : ClassCheck 1784 := by decide +kernel
  have c9 : ClassCheck 1785 := by decide +kernel
  have c10 : ClassCheck 1786 := by decide +kernel
  have c11 : ClassCheck 1787 := by decide +kernel
  have c12 : ClassCheck 1788 := by decide +kernel
  have c13 : ClassCheck 1789 := by decide +kernel
  have c14 : ClassCheck 1790 := by decide +kernel
  have c15 : ClassCheck 1791 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b112 : PLift (I 1792 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1792 := by decide +kernel
  have c1 : ClassCheck 1793 := by decide +kernel
  have c2 : ClassCheck 1794 := by decide +kernel
  have c3 : ClassCheck 1795 := by decide +kernel
  have c4 : ClassCheck 1796 := by decide +kernel
  have c5 : ClassCheck 1797 := by decide +kernel
  have c6 : ClassCheck 1798 := by decide +kernel
  have c7 : ClassCheck 1799 := by decide +kernel
  have c8 : ClassCheck 1800 := by decide +kernel
  have c9 : ClassCheck 1801 := by decide +kernel
  have c10 : ClassCheck 1802 := by decide +kernel
  have c11 : ClassCheck 1803 := by decide +kernel
  have c12 : ClassCheck 1804 := by decide +kernel
  have c13 : ClassCheck 1805 := by decide +kernel
  have c14 : ClassCheck 1806 := by decide +kernel
  have c15 : ClassCheck 1807 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b113 : PLift (I 1808 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1808 := by decide +kernel
  have c1 : ClassCheck 1809 := by decide +kernel
  have c2 : ClassCheck 1810 := by decide +kernel
  have c3 : ClassCheck 1811 := by decide +kernel
  have c4 : ClassCheck 1812 := by decide +kernel
  have c5 : ClassCheck 1813 := by decide +kernel
  have c6 : ClassCheck 1814 := by decide +kernel
  have c7 : ClassCheck 1815 := by decide +kernel
  have c8 : ClassCheck 1816 := by decide +kernel
  have c9 : ClassCheck 1817 := by decide +kernel
  have c10 : ClassCheck 1818 := by decide +kernel
  have c11 : ClassCheck 1819 := by decide +kernel
  have c12 : ClassCheck 1820 := by decide +kernel
  have c13 : ClassCheck 1821 := by decide +kernel
  have c14 : ClassCheck 1822 := by decide +kernel
  have c15 : ClassCheck 1823 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b114 : PLift (I 1824 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1824 := by decide +kernel
  have c1 : ClassCheck 1825 := by decide +kernel
  have c2 : ClassCheck 1826 := by decide +kernel
  have c3 : ClassCheck 1827 := by decide +kernel
  have c4 : ClassCheck 1828 := by decide +kernel
  have c5 : ClassCheck 1829 := by decide +kernel
  have c6 : ClassCheck 1830 := by decide +kernel
  have c7 : ClassCheck 1831 := by decide +kernel
  have c8 : ClassCheck 1832 := by decide +kernel
  have c9 : ClassCheck 1833 := by decide +kernel
  have c10 : ClassCheck 1834 := by decide +kernel
  have c11 : ClassCheck 1835 := by decide +kernel
  have c12 : ClassCheck 1836 := by decide +kernel
  have c13 : ClassCheck 1837 := by decide +kernel
  have c14 : ClassCheck 1838 := by decide +kernel
  have c15 : ClassCheck 1839 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b115 : PLift (I 1840 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1840 := by decide +kernel
  have c1 : ClassCheck 1841 := by decide +kernel
  have c2 : ClassCheck 1842 := by decide +kernel
  have c3 : ClassCheck 1843 := by decide +kernel
  have c4 : ClassCheck 1844 := by decide +kernel
  have c5 : ClassCheck 1845 := by decide +kernel
  have c6 : ClassCheck 1846 := by decide +kernel
  have c7 : ClassCheck 1847 := by decide +kernel
  have c8 : ClassCheck 1848 := by decide +kernel
  have c9 : ClassCheck 1849 := by decide +kernel
  have c10 : ClassCheck 1850 := by decide +kernel
  have c11 : ClassCheck 1851 := by decide +kernel
  have c12 : ClassCheck 1852 := by decide +kernel
  have c13 : ClassCheck 1853 := by decide +kernel
  have c14 : ClassCheck 1854 := by decide +kernel
  have c15 : ClassCheck 1855 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b116 : PLift (I 1856 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1856 := by decide +kernel
  have c1 : ClassCheck 1857 := by decide +kernel
  have c2 : ClassCheck 1858 := by decide +kernel
  have c3 : ClassCheck 1859 := by decide +kernel
  have c4 : ClassCheck 1860 := by decide +kernel
  have c5 : ClassCheck 1861 := by decide +kernel
  have c6 : ClassCheck 1862 := by decide +kernel
  have c7 : ClassCheck 1863 := by decide +kernel
  have c8 : ClassCheck 1864 := by decide +kernel
  have c9 : ClassCheck 1865 := by decide +kernel
  have c10 : ClassCheck 1866 := by decide +kernel
  have c11 : ClassCheck 1867 := by decide +kernel
  have c12 : ClassCheck 1868 := by decide +kernel
  have c13 : ClassCheck 1869 := by decide +kernel
  have c14 : ClassCheck 1870 := by decide +kernel
  have c15 : ClassCheck 1871 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b117 : PLift (I 1872 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1872 := by decide +kernel
  have c1 : ClassCheck 1873 := by decide +kernel
  have c2 : ClassCheck 1874 := by decide +kernel
  have c3 : ClassCheck 1875 := by decide +kernel
  have c4 : ClassCheck 1876 := by decide +kernel
  have c5 : ClassCheck 1877 := by decide +kernel
  have c6 : ClassCheck 1878 := by decide +kernel
  have c7 : ClassCheck 1879 := by decide +kernel
  have c8 : ClassCheck 1880 := by decide +kernel
  have c9 : ClassCheck 1881 := by decide +kernel
  have c10 : ClassCheck 1882 := by decide +kernel
  have c11 : ClassCheck 1883 := by decide +kernel
  have c12 : ClassCheck 1884 := by decide +kernel
  have c13 : ClassCheck 1885 := by decide +kernel
  have c14 : ClassCheck 1886 := by decide +kernel
  have c15 : ClassCheck 1887 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b118 : PLift (I 1888 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1888 := by decide +kernel
  have c1 : ClassCheck 1889 := by decide +kernel
  have c2 : ClassCheck 1890 := by decide +kernel
  have c3 : ClassCheck 1891 := by decide +kernel
  have c4 : ClassCheck 1892 := by decide +kernel
  have c5 : ClassCheck 1893 := by decide +kernel
  have c6 : ClassCheck 1894 := by decide +kernel
  have c7 : ClassCheck 1895 := by decide +kernel
  have c8 : ClassCheck 1896 := by decide +kernel
  have c9 : ClassCheck 1897 := by decide +kernel
  have c10 : ClassCheck 1898 := by decide +kernel
  have c11 : ClassCheck 1899 := by decide +kernel
  have c12 : ClassCheck 1900 := by decide +kernel
  have c13 : ClassCheck 1901 := by decide +kernel
  have c14 : ClassCheck 1902 := by decide +kernel
  have c15 : ClassCheck 1903 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b119 : PLift (I 1904 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1904 := by decide +kernel
  have c1 : ClassCheck 1905 := by decide +kernel
  have c2 : ClassCheck 1906 := by decide +kernel
  have c3 : ClassCheck 1907 := by decide +kernel
  have c4 : ClassCheck 1908 := by decide +kernel
  have c5 : ClassCheck 1909 := by decide +kernel
  have c6 : ClassCheck 1910 := by decide +kernel
  have c7 : ClassCheck 1911 := by decide +kernel
  have c8 : ClassCheck 1912 := by decide +kernel
  have c9 : ClassCheck 1913 := by decide +kernel
  have c10 : ClassCheck 1914 := by decide +kernel
  have c11 : ClassCheck 1915 := by decide +kernel
  have c12 : ClassCheck 1916 := by decide +kernel
  have c13 : ClassCheck 1917 := by decide +kernel
  have c14 : ClassCheck 1918 := by decide +kernel
  have c15 : ClassCheck 1919 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b120 : PLift (I 1920 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1920 := by decide +kernel
  have c1 : ClassCheck 1921 := by decide +kernel
  have c2 : ClassCheck 1922 := by decide +kernel
  have c3 : ClassCheck 1923 := by decide +kernel
  have c4 : ClassCheck 1924 := by decide +kernel
  have c5 : ClassCheck 1925 := by decide +kernel
  have c6 : ClassCheck 1926 := by decide +kernel
  have c7 : ClassCheck 1927 := by decide +kernel
  have c8 : ClassCheck 1928 := by decide +kernel
  have c9 : ClassCheck 1929 := by decide +kernel
  have c10 : ClassCheck 1930 := by decide +kernel
  have c11 : ClassCheck 1931 := by decide +kernel
  have c12 : ClassCheck 1932 := by decide +kernel
  have c13 : ClassCheck 1933 := by decide +kernel
  have c14 : ClassCheck 1934 := by decide +kernel
  have c15 : ClassCheck 1935 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b121 : PLift (I 1936 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1936 := by decide +kernel
  have c1 : ClassCheck 1937 := by decide +kernel
  have c2 : ClassCheck 1938 := by decide +kernel
  have c3 : ClassCheck 1939 := by decide +kernel
  have c4 : ClassCheck 1940 := by decide +kernel
  have c5 : ClassCheck 1941 := by decide +kernel
  have c6 : ClassCheck 1942 := by decide +kernel
  have c7 : ClassCheck 1943 := by decide +kernel
  have c8 : ClassCheck 1944 := by decide +kernel
  have c9 : ClassCheck 1945 := by decide +kernel
  have c10 : ClassCheck 1946 := by decide +kernel
  have c11 : ClassCheck 1947 := by decide +kernel
  have c12 : ClassCheck 1948 := by decide +kernel
  have c13 : ClassCheck 1949 := by decide +kernel
  have c14 : ClassCheck 1950 := by decide +kernel
  have c15 : ClassCheck 1951 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b122 : PLift (I 1952 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1952 := by decide +kernel
  have c1 : ClassCheck 1953 := by decide +kernel
  have c2 : ClassCheck 1954 := by decide +kernel
  have c3 : ClassCheck 1955 := by decide +kernel
  have c4 : ClassCheck 1956 := by decide +kernel
  have c5 : ClassCheck 1957 := by decide +kernel
  have c6 : ClassCheck 1958 := by decide +kernel
  have c7 : ClassCheck 1959 := by decide +kernel
  have c8 : ClassCheck 1960 := by decide +kernel
  have c9 : ClassCheck 1961 := by decide +kernel
  have c10 : ClassCheck 1962 := by decide +kernel
  have c11 : ClassCheck 1963 := by decide +kernel
  have c12 : ClassCheck 1964 := by decide +kernel
  have c13 : ClassCheck 1965 := by decide +kernel
  have c14 : ClassCheck 1966 := by decide +kernel
  have c15 : ClassCheck 1967 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b123 : PLift (I 1968 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1968 := by decide +kernel
  have c1 : ClassCheck 1969 := by decide +kernel
  have c2 : ClassCheck 1970 := by decide +kernel
  have c3 : ClassCheck 1971 := by decide +kernel
  have c4 : ClassCheck 1972 := by decide +kernel
  have c5 : ClassCheck 1973 := by decide +kernel
  have c6 : ClassCheck 1974 := by decide +kernel
  have c7 : ClassCheck 1975 := by decide +kernel
  have c8 : ClassCheck 1976 := by decide +kernel
  have c9 : ClassCheck 1977 := by decide +kernel
  have c10 : ClassCheck 1978 := by decide +kernel
  have c11 : ClassCheck 1979 := by decide +kernel
  have c12 : ClassCheck 1980 := by decide +kernel
  have c13 : ClassCheck 1981 := by decide +kernel
  have c14 : ClassCheck 1982 := by decide +kernel
  have c15 : ClassCheck 1983 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b124 : PLift (I 1984 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 1984 := by decide +kernel
  have c1 : ClassCheck 1985 := by decide +kernel
  have c2 : ClassCheck 1986 := by decide +kernel
  have c3 : ClassCheck 1987 := by decide +kernel
  have c4 : ClassCheck 1988 := by decide +kernel
  have c5 : ClassCheck 1989 := by decide +kernel
  have c6 : ClassCheck 1990 := by decide +kernel
  have c7 : ClassCheck 1991 := by decide +kernel
  have c8 : ClassCheck 1992 := by decide +kernel
  have c9 : ClassCheck 1993 := by decide +kernel
  have c10 : ClassCheck 1994 := by decide +kernel
  have c11 : ClassCheck 1995 := by decide +kernel
  have c12 : ClassCheck 1996 := by decide +kernel
  have c13 : ClassCheck 1997 := by decide +kernel
  have c14 : ClassCheck 1998 := by decide +kernel
  have c15 : ClassCheck 1999 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b125 : PLift (I 2000 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2000 := by decide +kernel
  have c1 : ClassCheck 2001 := by decide +kernel
  have c2 : ClassCheck 2002 := by decide +kernel
  have c3 : ClassCheck 2003 := by decide +kernel
  have c4 : ClassCheck 2004 := by decide +kernel
  have c5 : ClassCheck 2005 := by decide +kernel
  have c6 : ClassCheck 2006 := by decide +kernel
  have c7 : ClassCheck 2007 := by decide +kernel
  have c8 : ClassCheck 2008 := by decide +kernel
  have c9 : ClassCheck 2009 := by decide +kernel
  have c10 : ClassCheck 2010 := by decide +kernel
  have c11 : ClassCheck 2011 := by decide +kernel
  have c12 : ClassCheck 2012 := by decide +kernel
  have c13 : ClassCheck 2013 := by decide +kernel
  have c14 : ClassCheck 2014 := by decide +kernel
  have c15 : ClassCheck 2015 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b126 : PLift (I 2016 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2016 := by decide +kernel
  have c1 : ClassCheck 2017 := by decide +kernel
  have c2 : ClassCheck 2018 := by decide +kernel
  have c3 : ClassCheck 2019 := by decide +kernel
  have c4 : ClassCheck 2020 := by decide +kernel
  have c5 : ClassCheck 2021 := by decide +kernel
  have c6 : ClassCheck 2022 := by decide +kernel
  have c7 : ClassCheck 2023 := by decide +kernel
  have c8 : ClassCheck 2024 := by decide +kernel
  have c9 : ClassCheck 2025 := by decide +kernel
  have c10 : ClassCheck 2026 := by decide +kernel
  have c11 : ClassCheck 2027 := by decide +kernel
  have c12 : ClassCheck 2028 := by decide +kernel
  have c13 : ClassCheck 2029 := by decide +kernel
  have c14 : ClassCheck 2030 := by decide +kernel
  have c15 : ClassCheck 2031 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b127 : PLift (I 2032 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2032 := by decide +kernel
  have c1 : ClassCheck 2033 := by decide +kernel
  have c2 : ClassCheck 2034 := by decide +kernel
  have c3 : ClassCheck 2035 := by decide +kernel
  have c4 : ClassCheck 2036 := by decide +kernel
  have c5 : ClassCheck 2037 := by decide +kernel
  have c6 : ClassCheck 2038 := by decide +kernel
  have c7 : ClassCheck 2039 := by decide +kernel
  have c8 : ClassCheck 2040 := by decide +kernel
  have c9 : ClassCheck 2041 := by decide +kernel
  have c10 : ClassCheck 2042 := by decide +kernel
  have c11 : ClassCheck 2043 := by decide +kernel
  have c12 : ClassCheck 2044 := by decide +kernel
  have c13 : ClassCheck 2045 := by decide +kernel
  have c14 : ClassCheck 2046 := by decide +kernel
  have c15 : ClassCheck 2047 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b128 : PLift (I 2048 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2048 := by decide +kernel
  have c1 : ClassCheck 2049 := by decide +kernel
  have c2 : ClassCheck 2050 := by decide +kernel
  have c3 : ClassCheck 2051 := by decide +kernel
  have c4 : ClassCheck 2052 := by decide +kernel
  have c5 : ClassCheck 2053 := by decide +kernel
  have c6 : ClassCheck 2054 := by decide +kernel
  have c7 : ClassCheck 2055 := by decide +kernel
  have c8 : ClassCheck 2056 := by decide +kernel
  have c9 : ClassCheck 2057 := by decide +kernel
  have c10 : ClassCheck 2058 := by decide +kernel
  have c11 : ClassCheck 2059 := by decide +kernel
  have c12 : ClassCheck 2060 := by decide +kernel
  have c13 : ClassCheck 2061 := by decide +kernel
  have c14 : ClassCheck 2062 := by decide +kernel
  have c15 : ClassCheck 2063 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b129 : PLift (I 2064 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2064 := by decide +kernel
  have c1 : ClassCheck 2065 := by decide +kernel
  have c2 : ClassCheck 2066 := by decide +kernel
  have c3 : ClassCheck 2067 := by decide +kernel
  have c4 : ClassCheck 2068 := by decide +kernel
  have c5 : ClassCheck 2069 := by decide +kernel
  have c6 : ClassCheck 2070 := by decide +kernel
  have c7 : ClassCheck 2071 := by decide +kernel
  have c8 : ClassCheck 2072 := by decide +kernel
  have c9 : ClassCheck 2073 := by decide +kernel
  have c10 : ClassCheck 2074 := by decide +kernel
  have c11 : ClassCheck 2075 := by decide +kernel
  have c12 : ClassCheck 2076 := by decide +kernel
  have c13 : ClassCheck 2077 := by decide +kernel
  have c14 : ClassCheck 2078 := by decide +kernel
  have c15 : ClassCheck 2079 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b130 : PLift (I 2080 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2080 := by decide +kernel
  have c1 : ClassCheck 2081 := by decide +kernel
  have c2 : ClassCheck 2082 := by decide +kernel
  have c3 : ClassCheck 2083 := by decide +kernel
  have c4 : ClassCheck 2084 := by decide +kernel
  have c5 : ClassCheck 2085 := by decide +kernel
  have c6 : ClassCheck 2086 := by decide +kernel
  have c7 : ClassCheck 2087 := by decide +kernel
  have c8 : ClassCheck 2088 := by decide +kernel
  have c9 : ClassCheck 2089 := by decide +kernel
  have c10 : ClassCheck 2090 := by decide +kernel
  have c11 : ClassCheck 2091 := by decide +kernel
  have c12 : ClassCheck 2092 := by decide +kernel
  have c13 : ClassCheck 2093 := by decide +kernel
  have c14 : ClassCheck 2094 := by decide +kernel
  have c15 : ClassCheck 2095 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b131 : PLift (I 2096 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2096 := by decide +kernel
  have c1 : ClassCheck 2097 := by decide +kernel
  have c2 : ClassCheck 2098 := by decide +kernel
  have c3 : ClassCheck 2099 := by decide +kernel
  have c4 : ClassCheck 2100 := by decide +kernel
  have c5 : ClassCheck 2101 := by decide +kernel
  have c6 : ClassCheck 2102 := by decide +kernel
  have c7 : ClassCheck 2103 := by decide +kernel
  have c8 : ClassCheck 2104 := by decide +kernel
  have c9 : ClassCheck 2105 := by decide +kernel
  have c10 : ClassCheck 2106 := by decide +kernel
  have c11 : ClassCheck 2107 := by decide +kernel
  have c12 : ClassCheck 2108 := by decide +kernel
  have c13 : ClassCheck 2109 := by decide +kernel
  have c14 : ClassCheck 2110 := by decide +kernel
  have c15 : ClassCheck 2111 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b132 : PLift (I 2112 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2112 := by decide +kernel
  have c1 : ClassCheck 2113 := by decide +kernel
  have c2 : ClassCheck 2114 := by decide +kernel
  have c3 : ClassCheck 2115 := by decide +kernel
  have c4 : ClassCheck 2116 := by decide +kernel
  have c5 : ClassCheck 2117 := by decide +kernel
  have c6 : ClassCheck 2118 := by decide +kernel
  have c7 : ClassCheck 2119 := by decide +kernel
  have c8 : ClassCheck 2120 := by decide +kernel
  have c9 : ClassCheck 2121 := by decide +kernel
  have c10 : ClassCheck 2122 := by decide +kernel
  have c11 : ClassCheck 2123 := by decide +kernel
  have c12 : ClassCheck 2124 := by decide +kernel
  have c13 : ClassCheck 2125 := by decide +kernel
  have c14 : ClassCheck 2126 := by decide +kernel
  have c15 : ClassCheck 2127 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b133 : PLift (I 2128 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2128 := by decide +kernel
  have c1 : ClassCheck 2129 := by decide +kernel
  have c2 : ClassCheck 2130 := by decide +kernel
  have c3 : ClassCheck 2131 := by decide +kernel
  have c4 : ClassCheck 2132 := by decide +kernel
  have c5 : ClassCheck 2133 := by decide +kernel
  have c6 : ClassCheck 2134 := by decide +kernel
  have c7 : ClassCheck 2135 := by decide +kernel
  have c8 : ClassCheck 2136 := by decide +kernel
  have c9 : ClassCheck 2137 := by decide +kernel
  have c10 : ClassCheck 2138 := by decide +kernel
  have c11 : ClassCheck 2139 := by decide +kernel
  have c12 : ClassCheck 2140 := by decide +kernel
  have c13 : ClassCheck 2141 := by decide +kernel
  have c14 : ClassCheck 2142 := by decide +kernel
  have c15 : ClassCheck 2143 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b134 : PLift (I 2144 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2144 := by decide +kernel
  have c1 : ClassCheck 2145 := by decide +kernel
  have c2 : ClassCheck 2146 := by decide +kernel
  have c3 : ClassCheck 2147 := by decide +kernel
  have c4 : ClassCheck 2148 := by decide +kernel
  have c5 : ClassCheck 2149 := by decide +kernel
  have c6 : ClassCheck 2150 := by decide +kernel
  have c7 : ClassCheck 2151 := by decide +kernel
  have c8 : ClassCheck 2152 := by decide +kernel
  have c9 : ClassCheck 2153 := by decide +kernel
  have c10 : ClassCheck 2154 := by decide +kernel
  have c11 : ClassCheck 2155 := by decide +kernel
  have c12 : ClassCheck 2156 := by decide +kernel
  have c13 : ClassCheck 2157 := by decide +kernel
  have c14 : ClassCheck 2158 := by decide +kernel
  have c15 : ClassCheck 2159 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b135 : PLift (I 2160 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2160 := by decide +kernel
  have c1 : ClassCheck 2161 := by decide +kernel
  have c2 : ClassCheck 2162 := by decide +kernel
  have c3 : ClassCheck 2163 := by decide +kernel
  have c4 : ClassCheck 2164 := by decide +kernel
  have c5 : ClassCheck 2165 := by decide +kernel
  have c6 : ClassCheck 2166 := by decide +kernel
  have c7 : ClassCheck 2167 := by decide +kernel
  have c8 : ClassCheck 2168 := by decide +kernel
  have c9 : ClassCheck 2169 := by decide +kernel
  have c10 : ClassCheck 2170 := by decide +kernel
  have c11 : ClassCheck 2171 := by decide +kernel
  have c12 : ClassCheck 2172 := by decide +kernel
  have c13 : ClassCheck 2173 := by decide +kernel
  have c14 : ClassCheck 2174 := by decide +kernel
  have c15 : ClassCheck 2175 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b136 : PLift (I 2176 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2176 := by decide +kernel
  have c1 : ClassCheck 2177 := by decide +kernel
  have c2 : ClassCheck 2178 := by decide +kernel
  have c3 : ClassCheck 2179 := by decide +kernel
  have c4 : ClassCheck 2180 := by decide +kernel
  have c5 : ClassCheck 2181 := by decide +kernel
  have c6 : ClassCheck 2182 := by decide +kernel
  have c7 : ClassCheck 2183 := by decide +kernel
  have c8 : ClassCheck 2184 := by decide +kernel
  have c9 : ClassCheck 2185 := by decide +kernel
  have c10 : ClassCheck 2186 := by decide +kernel
  have c11 : ClassCheck 2187 := by decide +kernel
  have c12 : ClassCheck 2188 := by decide +kernel
  have c13 : ClassCheck 2189 := by decide +kernel
  have c14 : ClassCheck 2190 := by decide +kernel
  have c15 : ClassCheck 2191 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b137 : PLift (I 2192 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2192 := by decide +kernel
  have c1 : ClassCheck 2193 := by decide +kernel
  have c2 : ClassCheck 2194 := by decide +kernel
  have c3 : ClassCheck 2195 := by decide +kernel
  have c4 : ClassCheck 2196 := by decide +kernel
  have c5 : ClassCheck 2197 := by decide +kernel
  have c6 : ClassCheck 2198 := by decide +kernel
  have c7 : ClassCheck 2199 := by decide +kernel
  have c8 : ClassCheck 2200 := by decide +kernel
  have c9 : ClassCheck 2201 := by decide +kernel
  have c10 : ClassCheck 2202 := by decide +kernel
  have c11 : ClassCheck 2203 := by decide +kernel
  have c12 : ClassCheck 2204 := by decide +kernel
  have c13 : ClassCheck 2205 := by decide +kernel
  have c14 : ClassCheck 2206 := by decide +kernel
  have c15 : ClassCheck 2207 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b138 : PLift (I 2208 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2208 := by decide +kernel
  have c1 : ClassCheck 2209 := by decide +kernel
  have c2 : ClassCheck 2210 := by decide +kernel
  have c3 : ClassCheck 2211 := by decide +kernel
  have c4 : ClassCheck 2212 := by decide +kernel
  have c5 : ClassCheck 2213 := by decide +kernel
  have c6 : ClassCheck 2214 := by decide +kernel
  have c7 : ClassCheck 2215 := by decide +kernel
  have c8 : ClassCheck 2216 := by decide +kernel
  have c9 : ClassCheck 2217 := by decide +kernel
  have c10 : ClassCheck 2218 := by decide +kernel
  have c11 : ClassCheck 2219 := by decide +kernel
  have c12 : ClassCheck 2220 := by decide +kernel
  have c13 : ClassCheck 2221 := by decide +kernel
  have c14 : ClassCheck 2222 := by decide +kernel
  have c15 : ClassCheck 2223 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b139 : PLift (I 2224 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2224 := by decide +kernel
  have c1 : ClassCheck 2225 := by decide +kernel
  have c2 : ClassCheck 2226 := by decide +kernel
  have c3 : ClassCheck 2227 := by decide +kernel
  have c4 : ClassCheck 2228 := by decide +kernel
  have c5 : ClassCheck 2229 := by decide +kernel
  have c6 : ClassCheck 2230 := by decide +kernel
  have c7 : ClassCheck 2231 := by decide +kernel
  have c8 : ClassCheck 2232 := by decide +kernel
  have c9 : ClassCheck 2233 := by decide +kernel
  have c10 : ClassCheck 2234 := by decide +kernel
  have c11 : ClassCheck 2235 := by decide +kernel
  have c12 : ClassCheck 2236 := by decide +kernel
  have c13 : ClassCheck 2237 := by decide +kernel
  have c14 : ClassCheck 2238 := by decide +kernel
  have c15 : ClassCheck 2239 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b140 : PLift (I 2240 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2240 := by decide +kernel
  have c1 : ClassCheck 2241 := by decide +kernel
  have c2 : ClassCheck 2242 := by decide +kernel
  have c3 : ClassCheck 2243 := by decide +kernel
  have c4 : ClassCheck 2244 := by decide +kernel
  have c5 : ClassCheck 2245 := by decide +kernel
  have c6 : ClassCheck 2246 := by decide +kernel
  have c7 : ClassCheck 2247 := by decide +kernel
  have c8 : ClassCheck 2248 := by decide +kernel
  have c9 : ClassCheck 2249 := by decide +kernel
  have c10 : ClassCheck 2250 := by decide +kernel
  have c11 : ClassCheck 2251 := by decide +kernel
  have c12 : ClassCheck 2252 := by decide +kernel
  have c13 : ClassCheck 2253 := by decide +kernel
  have c14 : ClassCheck 2254 := by decide +kernel
  have c15 : ClassCheck 2255 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b141 : PLift (I 2256 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2256 := by decide +kernel
  have c1 : ClassCheck 2257 := by decide +kernel
  have c2 : ClassCheck 2258 := by decide +kernel
  have c3 : ClassCheck 2259 := by decide +kernel
  have c4 : ClassCheck 2260 := by decide +kernel
  have c5 : ClassCheck 2261 := by decide +kernel
  have c6 : ClassCheck 2262 := by decide +kernel
  have c7 : ClassCheck 2263 := by decide +kernel
  have c8 : ClassCheck 2264 := by decide +kernel
  have c9 : ClassCheck 2265 := by decide +kernel
  have c10 : ClassCheck 2266 := by decide +kernel
  have c11 : ClassCheck 2267 := by decide +kernel
  have c12 : ClassCheck 2268 := by decide +kernel
  have c13 : ClassCheck 2269 := by decide +kernel
  have c14 : ClassCheck 2270 := by decide +kernel
  have c15 : ClassCheck 2271 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b142 : PLift (I 2272 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2272 := by decide +kernel
  have c1 : ClassCheck 2273 := by decide +kernel
  have c2 : ClassCheck 2274 := by decide +kernel
  have c3 : ClassCheck 2275 := by decide +kernel
  have c4 : ClassCheck 2276 := by decide +kernel
  have c5 : ClassCheck 2277 := by decide +kernel
  have c6 : ClassCheck 2278 := by decide +kernel
  have c7 : ClassCheck 2279 := by decide +kernel
  have c8 : ClassCheck 2280 := by decide +kernel
  have c9 : ClassCheck 2281 := by decide +kernel
  have c10 : ClassCheck 2282 := by decide +kernel
  have c11 : ClassCheck 2283 := by decide +kernel
  have c12 : ClassCheck 2284 := by decide +kernel
  have c13 : ClassCheck 2285 := by decide +kernel
  have c14 : ClassCheck 2286 := by decide +kernel
  have c15 : ClassCheck 2287 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b143 : PLift (I 2288 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2288 := by decide +kernel
  have c1 : ClassCheck 2289 := by decide +kernel
  have c2 : ClassCheck 2290 := by decide +kernel
  have c3 : ClassCheck 2291 := by decide +kernel
  have c4 : ClassCheck 2292 := by decide +kernel
  have c5 : ClassCheck 2293 := by decide +kernel
  have c6 : ClassCheck 2294 := by decide +kernel
  have c7 : ClassCheck 2295 := by decide +kernel
  have c8 : ClassCheck 2296 := by decide +kernel
  have c9 : ClassCheck 2297 := by decide +kernel
  have c10 : ClassCheck 2298 := by decide +kernel
  have c11 : ClassCheck 2299 := by decide +kernel
  have c12 : ClassCheck 2300 := by decide +kernel
  have c13 : ClassCheck 2301 := by decide +kernel
  have c14 : ClassCheck 2302 := by decide +kernel
  have c15 : ClassCheck 2303 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b144 : PLift (I 2304 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2304 := by decide +kernel
  have c1 : ClassCheck 2305 := by decide +kernel
  have c2 : ClassCheck 2306 := by decide +kernel
  have c3 : ClassCheck 2307 := by decide +kernel
  have c4 : ClassCheck 2308 := by decide +kernel
  have c5 : ClassCheck 2309 := by decide +kernel
  have c6 : ClassCheck 2310 := by decide +kernel
  have c7 : ClassCheck 2311 := by decide +kernel
  have c8 : ClassCheck 2312 := by decide +kernel
  have c9 : ClassCheck 2313 := by decide +kernel
  have c10 : ClassCheck 2314 := by decide +kernel
  have c11 : ClassCheck 2315 := by decide +kernel
  have c12 : ClassCheck 2316 := by decide +kernel
  have c13 : ClassCheck 2317 := by decide +kernel
  have c14 : ClassCheck 2318 := by decide +kernel
  have c15 : ClassCheck 2319 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b145 : PLift (I 2320 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2320 := by decide +kernel
  have c1 : ClassCheck 2321 := by decide +kernel
  have c2 : ClassCheck 2322 := by decide +kernel
  have c3 : ClassCheck 2323 := by decide +kernel
  have c4 : ClassCheck 2324 := by decide +kernel
  have c5 : ClassCheck 2325 := by decide +kernel
  have c6 : ClassCheck 2326 := by decide +kernel
  have c7 : ClassCheck 2327 := by decide +kernel
  have c8 : ClassCheck 2328 := by decide +kernel
  have c9 : ClassCheck 2329 := by decide +kernel
  have c10 : ClassCheck 2330 := by decide +kernel
  have c11 : ClassCheck 2331 := by decide +kernel
  have c12 : ClassCheck 2332 := by decide +kernel
  have c13 : ClassCheck 2333 := by decide +kernel
  have c14 : ClassCheck 2334 := by decide +kernel
  have c15 : ClassCheck 2335 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b146 : PLift (I 2336 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2336 := by decide +kernel
  have c1 : ClassCheck 2337 := by decide +kernel
  have c2 : ClassCheck 2338 := by decide +kernel
  have c3 : ClassCheck 2339 := by decide +kernel
  have c4 : ClassCheck 2340 := by decide +kernel
  have c5 : ClassCheck 2341 := by decide +kernel
  have c6 : ClassCheck 2342 := by decide +kernel
  have c7 : ClassCheck 2343 := by decide +kernel
  have c8 : ClassCheck 2344 := by decide +kernel
  have c9 : ClassCheck 2345 := by decide +kernel
  have c10 : ClassCheck 2346 := by decide +kernel
  have c11 : ClassCheck 2347 := by decide +kernel
  have c12 : ClassCheck 2348 := by decide +kernel
  have c13 : ClassCheck 2349 := by decide +kernel
  have c14 : ClassCheck 2350 := by decide +kernel
  have c15 : ClassCheck 2351 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b147 : PLift (I 2352 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2352 := by decide +kernel
  have c1 : ClassCheck 2353 := by decide +kernel
  have c2 : ClassCheck 2354 := by decide +kernel
  have c3 : ClassCheck 2355 := by decide +kernel
  have c4 : ClassCheck 2356 := by decide +kernel
  have c5 : ClassCheck 2357 := by decide +kernel
  have c6 : ClassCheck 2358 := by decide +kernel
  have c7 : ClassCheck 2359 := by decide +kernel
  have c8 : ClassCheck 2360 := by decide +kernel
  have c9 : ClassCheck 2361 := by decide +kernel
  have c10 : ClassCheck 2362 := by decide +kernel
  have c11 : ClassCheck 2363 := by decide +kernel
  have c12 : ClassCheck 2364 := by decide +kernel
  have c13 : ClassCheck 2365 := by decide +kernel
  have c14 : ClassCheck 2366 := by decide +kernel
  have c15 : ClassCheck 2367 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b148 : PLift (I 2368 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2368 := by decide +kernel
  have c1 : ClassCheck 2369 := by decide +kernel
  have c2 : ClassCheck 2370 := by decide +kernel
  have c3 : ClassCheck 2371 := by decide +kernel
  have c4 : ClassCheck 2372 := by decide +kernel
  have c5 : ClassCheck 2373 := by decide +kernel
  have c6 : ClassCheck 2374 := by decide +kernel
  have c7 : ClassCheck 2375 := by decide +kernel
  have c8 : ClassCheck 2376 := by decide +kernel
  have c9 : ClassCheck 2377 := by decide +kernel
  have c10 : ClassCheck 2378 := by decide +kernel
  have c11 : ClassCheck 2379 := by decide +kernel
  have c12 : ClassCheck 2380 := by decide +kernel
  have c13 : ClassCheck 2381 := by decide +kernel
  have c14 : ClassCheck 2382 := by decide +kernel
  have c15 : ClassCheck 2383 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b149 : PLift (I 2384 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2384 := by decide +kernel
  have c1 : ClassCheck 2385 := by decide +kernel
  have c2 : ClassCheck 2386 := by decide +kernel
  have c3 : ClassCheck 2387 := by decide +kernel
  have c4 : ClassCheck 2388 := by decide +kernel
  have c5 : ClassCheck 2389 := by decide +kernel
  have c6 : ClassCheck 2390 := by decide +kernel
  have c7 : ClassCheck 2391 := by decide +kernel
  have c8 : ClassCheck 2392 := by decide +kernel
  have c9 : ClassCheck 2393 := by decide +kernel
  have c10 : ClassCheck 2394 := by decide +kernel
  have c11 : ClassCheck 2395 := by decide +kernel
  have c12 : ClassCheck 2396 := by decide +kernel
  have c13 : ClassCheck 2397 := by decide +kernel
  have c14 : ClassCheck 2398 := by decide +kernel
  have c15 : ClassCheck 2399 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b150 : PLift (I 2400 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2400 := by decide +kernel
  have c1 : ClassCheck 2401 := by decide +kernel
  have c2 : ClassCheck 2402 := by decide +kernel
  have c3 : ClassCheck 2403 := by decide +kernel
  have c4 : ClassCheck 2404 := by decide +kernel
  have c5 : ClassCheck 2405 := by decide +kernel
  have c6 : ClassCheck 2406 := by decide +kernel
  have c7 : ClassCheck 2407 := by decide +kernel
  have c8 : ClassCheck 2408 := by decide +kernel
  have c9 : ClassCheck 2409 := by decide +kernel
  have c10 : ClassCheck 2410 := by decide +kernel
  have c11 : ClassCheck 2411 := by decide +kernel
  have c12 : ClassCheck 2412 := by decide +kernel
  have c13 : ClassCheck 2413 := by decide +kernel
  have c14 : ClassCheck 2414 := by decide +kernel
  have c15 : ClassCheck 2415 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b151 : PLift (I 2416 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2416 := by decide +kernel
  have c1 : ClassCheck 2417 := by decide +kernel
  have c2 : ClassCheck 2418 := by decide +kernel
  have c3 : ClassCheck 2419 := by decide +kernel
  have c4 : ClassCheck 2420 := by decide +kernel
  have c5 : ClassCheck 2421 := by decide +kernel
  have c6 : ClassCheck 2422 := by decide +kernel
  have c7 : ClassCheck 2423 := by decide +kernel
  have c8 : ClassCheck 2424 := by decide +kernel
  have c9 : ClassCheck 2425 := by decide +kernel
  have c10 : ClassCheck 2426 := by decide +kernel
  have c11 : ClassCheck 2427 := by decide +kernel
  have c12 : ClassCheck 2428 := by decide +kernel
  have c13 : ClassCheck 2429 := by decide +kernel
  have c14 : ClassCheck 2430 := by decide +kernel
  have c15 : ClassCheck 2431 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b152 : PLift (I 2432 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2432 := by decide +kernel
  have c1 : ClassCheck 2433 := by decide +kernel
  have c2 : ClassCheck 2434 := by decide +kernel
  have c3 : ClassCheck 2435 := by decide +kernel
  have c4 : ClassCheck 2436 := by decide +kernel
  have c5 : ClassCheck 2437 := by decide +kernel
  have c6 : ClassCheck 2438 := by decide +kernel
  have c7 : ClassCheck 2439 := by decide +kernel
  have c8 : ClassCheck 2440 := by decide +kernel
  have c9 : ClassCheck 2441 := by decide +kernel
  have c10 : ClassCheck 2442 := by decide +kernel
  have c11 : ClassCheck 2443 := by decide +kernel
  have c12 : ClassCheck 2444 := by decide +kernel
  have c13 : ClassCheck 2445 := by decide +kernel
  have c14 : ClassCheck 2446 := by decide +kernel
  have c15 : ClassCheck 2447 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b153 : PLift (I 2448 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2448 := by decide +kernel
  have c1 : ClassCheck 2449 := by decide +kernel
  have c2 : ClassCheck 2450 := by decide +kernel
  have c3 : ClassCheck 2451 := by decide +kernel
  have c4 : ClassCheck 2452 := by decide +kernel
  have c5 : ClassCheck 2453 := by decide +kernel
  have c6 : ClassCheck 2454 := by decide +kernel
  have c7 : ClassCheck 2455 := by decide +kernel
  have c8 : ClassCheck 2456 := by decide +kernel
  have c9 : ClassCheck 2457 := by decide +kernel
  have c10 : ClassCheck 2458 := by decide +kernel
  have c11 : ClassCheck 2459 := by decide +kernel
  have c12 : ClassCheck 2460 := by decide +kernel
  have c13 : ClassCheck 2461 := by decide +kernel
  have c14 : ClassCheck 2462 := by decide +kernel
  have c15 : ClassCheck 2463 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b154 : PLift (I 2464 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2464 := by decide +kernel
  have c1 : ClassCheck 2465 := by decide +kernel
  have c2 : ClassCheck 2466 := by decide +kernel
  have c3 : ClassCheck 2467 := by decide +kernel
  have c4 : ClassCheck 2468 := by decide +kernel
  have c5 : ClassCheck 2469 := by decide +kernel
  have c6 : ClassCheck 2470 := by decide +kernel
  have c7 : ClassCheck 2471 := by decide +kernel
  have c8 : ClassCheck 2472 := by decide +kernel
  have c9 : ClassCheck 2473 := by decide +kernel
  have c10 : ClassCheck 2474 := by decide +kernel
  have c11 : ClassCheck 2475 := by decide +kernel
  have c12 : ClassCheck 2476 := by decide +kernel
  have c13 : ClassCheck 2477 := by decide +kernel
  have c14 : ClassCheck 2478 := by decide +kernel
  have c15 : ClassCheck 2479 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b155 : PLift (I 2480 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2480 := by decide +kernel
  have c1 : ClassCheck 2481 := by decide +kernel
  have c2 : ClassCheck 2482 := by decide +kernel
  have c3 : ClassCheck 2483 := by decide +kernel
  have c4 : ClassCheck 2484 := by decide +kernel
  have c5 : ClassCheck 2485 := by decide +kernel
  have c6 : ClassCheck 2486 := by decide +kernel
  have c7 : ClassCheck 2487 := by decide +kernel
  have c8 : ClassCheck 2488 := by decide +kernel
  have c9 : ClassCheck 2489 := by decide +kernel
  have c10 : ClassCheck 2490 := by decide +kernel
  have c11 : ClassCheck 2491 := by decide +kernel
  have c12 : ClassCheck 2492 := by decide +kernel
  have c13 : ClassCheck 2493 := by decide +kernel
  have c14 : ClassCheck 2494 := by decide +kernel
  have c15 : ClassCheck 2495 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b156 : PLift (I 2496 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2496 := by decide +kernel
  have c1 : ClassCheck 2497 := by decide +kernel
  have c2 : ClassCheck 2498 := by decide +kernel
  have c3 : ClassCheck 2499 := by decide +kernel
  have c4 : ClassCheck 2500 := by decide +kernel
  have c5 : ClassCheck 2501 := by decide +kernel
  have c6 : ClassCheck 2502 := by decide +kernel
  have c7 : ClassCheck 2503 := by decide +kernel
  have c8 : ClassCheck 2504 := by decide +kernel
  have c9 : ClassCheck 2505 := by decide +kernel
  have c10 : ClassCheck 2506 := by decide +kernel
  have c11 : ClassCheck 2507 := by decide +kernel
  have c12 : ClassCheck 2508 := by decide +kernel
  have c13 : ClassCheck 2509 := by decide +kernel
  have c14 : ClassCheck 2510 := by decide +kernel
  have c15 : ClassCheck 2511 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b157 : PLift (I 2512 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2512 := by decide +kernel
  have c1 : ClassCheck 2513 := by decide +kernel
  have c2 : ClassCheck 2514 := by decide +kernel
  have c3 : ClassCheck 2515 := by decide +kernel
  have c4 : ClassCheck 2516 := by decide +kernel
  have c5 : ClassCheck 2517 := by decide +kernel
  have c6 : ClassCheck 2518 := by decide +kernel
  have c7 : ClassCheck 2519 := by decide +kernel
  have c8 : ClassCheck 2520 := by decide +kernel
  have c9 : ClassCheck 2521 := by decide +kernel
  have c10 : ClassCheck 2522 := by decide +kernel
  have c11 : ClassCheck 2523 := by decide +kernel
  have c12 : ClassCheck 2524 := by decide +kernel
  have c13 : ClassCheck 2525 := by decide +kernel
  have c14 : ClassCheck 2526 := by decide +kernel
  have c15 : ClassCheck 2527 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b158 : PLift (I 2528 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2528 := by decide +kernel
  have c1 : ClassCheck 2529 := by decide +kernel
  have c2 : ClassCheck 2530 := by decide +kernel
  have c3 : ClassCheck 2531 := by decide +kernel
  have c4 : ClassCheck 2532 := by decide +kernel
  have c5 : ClassCheck 2533 := by decide +kernel
  have c6 : ClassCheck 2534 := by decide +kernel
  have c7 : ClassCheck 2535 := by decide +kernel
  have c8 : ClassCheck 2536 := by decide +kernel
  have c9 : ClassCheck 2537 := by decide +kernel
  have c10 : ClassCheck 2538 := by decide +kernel
  have c11 : ClassCheck 2539 := by decide +kernel
  have c12 : ClassCheck 2540 := by decide +kernel
  have c13 : ClassCheck 2541 := by decide +kernel
  have c14 : ClassCheck 2542 := by decide +kernel
  have c15 : ClassCheck 2543 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b159 : PLift (I 2544 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2544 := by decide +kernel
  have c1 : ClassCheck 2545 := by decide +kernel
  have c2 : ClassCheck 2546 := by decide +kernel
  have c3 : ClassCheck 2547 := by decide +kernel
  have c4 : ClassCheck 2548 := by decide +kernel
  have c5 : ClassCheck 2549 := by decide +kernel
  have c6 : ClassCheck 2550 := by decide +kernel
  have c7 : ClassCheck 2551 := by decide +kernel
  have c8 : ClassCheck 2552 := by decide +kernel
  have c9 : ClassCheck 2553 := by decide +kernel
  have c10 : ClassCheck 2554 := by decide +kernel
  have c11 : ClassCheck 2555 := by decide +kernel
  have c12 : ClassCheck 2556 := by decide +kernel
  have c13 : ClassCheck 2557 := by decide +kernel
  have c14 : ClassCheck 2558 := by decide +kernel
  have c15 : ClassCheck 2559 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b160 : PLift (I 2560 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2560 := by decide +kernel
  have c1 : ClassCheck 2561 := by decide +kernel
  have c2 : ClassCheck 2562 := by decide +kernel
  have c3 : ClassCheck 2563 := by decide +kernel
  have c4 : ClassCheck 2564 := by decide +kernel
  have c5 : ClassCheck 2565 := by decide +kernel
  have c6 : ClassCheck 2566 := by decide +kernel
  have c7 : ClassCheck 2567 := by decide +kernel
  have c8 : ClassCheck 2568 := by decide +kernel
  have c9 : ClassCheck 2569 := by decide +kernel
  have c10 : ClassCheck 2570 := by decide +kernel
  have c11 : ClassCheck 2571 := by decide +kernel
  have c12 : ClassCheck 2572 := by decide +kernel
  have c13 : ClassCheck 2573 := by decide +kernel
  have c14 : ClassCheck 2574 := by decide +kernel
  have c15 : ClassCheck 2575 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b161 : PLift (I 2576 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2576 := by decide +kernel
  have c1 : ClassCheck 2577 := by decide +kernel
  have c2 : ClassCheck 2578 := by decide +kernel
  have c3 : ClassCheck 2579 := by decide +kernel
  have c4 : ClassCheck 2580 := by decide +kernel
  have c5 : ClassCheck 2581 := by decide +kernel
  have c6 : ClassCheck 2582 := by decide +kernel
  have c7 : ClassCheck 2583 := by decide +kernel
  have c8 : ClassCheck 2584 := by decide +kernel
  have c9 : ClassCheck 2585 := by decide +kernel
  have c10 : ClassCheck 2586 := by decide +kernel
  have c11 : ClassCheck 2587 := by decide +kernel
  have c12 : ClassCheck 2588 := by decide +kernel
  have c13 : ClassCheck 2589 := by decide +kernel
  have c14 : ClassCheck 2590 := by decide +kernel
  have c15 : ClassCheck 2591 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b162 : PLift (I 2592 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2592 := by decide +kernel
  have c1 : ClassCheck 2593 := by decide +kernel
  have c2 : ClassCheck 2594 := by decide +kernel
  have c3 : ClassCheck 2595 := by decide +kernel
  have c4 : ClassCheck 2596 := by decide +kernel
  have c5 : ClassCheck 2597 := by decide +kernel
  have c6 : ClassCheck 2598 := by decide +kernel
  have c7 : ClassCheck 2599 := by decide +kernel
  have c8 : ClassCheck 2600 := by decide +kernel
  have c9 : ClassCheck 2601 := by decide +kernel
  have c10 : ClassCheck 2602 := by decide +kernel
  have c11 : ClassCheck 2603 := by decide +kernel
  have c12 : ClassCheck 2604 := by decide +kernel
  have c13 : ClassCheck 2605 := by decide +kernel
  have c14 : ClassCheck 2606 := by decide +kernel
  have c15 : ClassCheck 2607 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b163 : PLift (I 2608 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2608 := by decide +kernel
  have c1 : ClassCheck 2609 := by decide +kernel
  have c2 : ClassCheck 2610 := by decide +kernel
  have c3 : ClassCheck 2611 := by decide +kernel
  have c4 : ClassCheck 2612 := by decide +kernel
  have c5 : ClassCheck 2613 := by decide +kernel
  have c6 : ClassCheck 2614 := by decide +kernel
  have c7 : ClassCheck 2615 := by decide +kernel
  have c8 : ClassCheck 2616 := by decide +kernel
  have c9 : ClassCheck 2617 := by decide +kernel
  have c10 : ClassCheck 2618 := by decide +kernel
  have c11 : ClassCheck 2619 := by decide +kernel
  have c12 : ClassCheck 2620 := by decide +kernel
  have c13 : ClassCheck 2621 := by decide +kernel
  have c14 : ClassCheck 2622 := by decide +kernel
  have c15 : ClassCheck 2623 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b164 : PLift (I 2624 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2624 := by decide +kernel
  have c1 : ClassCheck 2625 := by decide +kernel
  have c2 : ClassCheck 2626 := by decide +kernel
  have c3 : ClassCheck 2627 := by decide +kernel
  have c4 : ClassCheck 2628 := by decide +kernel
  have c5 : ClassCheck 2629 := by decide +kernel
  have c6 : ClassCheck 2630 := by decide +kernel
  have c7 : ClassCheck 2631 := by decide +kernel
  have c8 : ClassCheck 2632 := by decide +kernel
  have c9 : ClassCheck 2633 := by decide +kernel
  have c10 : ClassCheck 2634 := by decide +kernel
  have c11 : ClassCheck 2635 := by decide +kernel
  have c12 : ClassCheck 2636 := by decide +kernel
  have c13 : ClassCheck 2637 := by decide +kernel
  have c14 : ClassCheck 2638 := by decide +kernel
  have c15 : ClassCheck 2639 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b165 : PLift (I 2640 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2640 := by decide +kernel
  have c1 : ClassCheck 2641 := by decide +kernel
  have c2 : ClassCheck 2642 := by decide +kernel
  have c3 : ClassCheck 2643 := by decide +kernel
  have c4 : ClassCheck 2644 := by decide +kernel
  have c5 : ClassCheck 2645 := by decide +kernel
  have c6 : ClassCheck 2646 := by decide +kernel
  have c7 : ClassCheck 2647 := by decide +kernel
  have c8 : ClassCheck 2648 := by decide +kernel
  have c9 : ClassCheck 2649 := by decide +kernel
  have c10 : ClassCheck 2650 := by decide +kernel
  have c11 : ClassCheck 2651 := by decide +kernel
  have c12 : ClassCheck 2652 := by decide +kernel
  have c13 : ClassCheck 2653 := by decide +kernel
  have c14 : ClassCheck 2654 := by decide +kernel
  have c15 : ClassCheck 2655 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b166 : PLift (I 2656 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2656 := by decide +kernel
  have c1 : ClassCheck 2657 := by decide +kernel
  have c2 : ClassCheck 2658 := by decide +kernel
  have c3 : ClassCheck 2659 := by decide +kernel
  have c4 : ClassCheck 2660 := by decide +kernel
  have c5 : ClassCheck 2661 := by decide +kernel
  have c6 : ClassCheck 2662 := by decide +kernel
  have c7 : ClassCheck 2663 := by decide +kernel
  have c8 : ClassCheck 2664 := by decide +kernel
  have c9 : ClassCheck 2665 := by decide +kernel
  have c10 : ClassCheck 2666 := by decide +kernel
  have c11 : ClassCheck 2667 := by decide +kernel
  have c12 : ClassCheck 2668 := by decide +kernel
  have c13 : ClassCheck 2669 := by decide +kernel
  have c14 : ClassCheck 2670 := by decide +kernel
  have c15 : ClassCheck 2671 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b167 : PLift (I 2672 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2672 := by decide +kernel
  have c1 : ClassCheck 2673 := by decide +kernel
  have c2 : ClassCheck 2674 := by decide +kernel
  have c3 : ClassCheck 2675 := by decide +kernel
  have c4 : ClassCheck 2676 := by decide +kernel
  have c5 : ClassCheck 2677 := by decide +kernel
  have c6 : ClassCheck 2678 := by decide +kernel
  have c7 : ClassCheck 2679 := by decide +kernel
  have c8 : ClassCheck 2680 := by decide +kernel
  have c9 : ClassCheck 2681 := by decide +kernel
  have c10 : ClassCheck 2682 := by decide +kernel
  have c11 : ClassCheck 2683 := by decide +kernel
  have c12 : ClassCheck 2684 := by decide +kernel
  have c13 : ClassCheck 2685 := by decide +kernel
  have c14 : ClassCheck 2686 := by decide +kernel
  have c15 : ClassCheck 2687 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b168 : PLift (I 2688 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2688 := by decide +kernel
  have c1 : ClassCheck 2689 := by decide +kernel
  have c2 : ClassCheck 2690 := by decide +kernel
  have c3 : ClassCheck 2691 := by decide +kernel
  have c4 : ClassCheck 2692 := by decide +kernel
  have c5 : ClassCheck 2693 := by decide +kernel
  have c6 : ClassCheck 2694 := by decide +kernel
  have c7 : ClassCheck 2695 := by decide +kernel
  have c8 : ClassCheck 2696 := by decide +kernel
  have c9 : ClassCheck 2697 := by decide +kernel
  have c10 : ClassCheck 2698 := by decide +kernel
  have c11 : ClassCheck 2699 := by decide +kernel
  have c12 : ClassCheck 2700 := by decide +kernel
  have c13 : ClassCheck 2701 := by decide +kernel
  have c14 : ClassCheck 2702 := by decide +kernel
  have c15 : ClassCheck 2703 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b169 : PLift (I 2704 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2704 := by decide +kernel
  have c1 : ClassCheck 2705 := by decide +kernel
  have c2 : ClassCheck 2706 := by decide +kernel
  have c3 : ClassCheck 2707 := by decide +kernel
  have c4 : ClassCheck 2708 := by decide +kernel
  have c5 : ClassCheck 2709 := by decide +kernel
  have c6 : ClassCheck 2710 := by decide +kernel
  have c7 : ClassCheck 2711 := by decide +kernel
  have c8 : ClassCheck 2712 := by decide +kernel
  have c9 : ClassCheck 2713 := by decide +kernel
  have c10 : ClassCheck 2714 := by decide +kernel
  have c11 : ClassCheck 2715 := by decide +kernel
  have c12 : ClassCheck 2716 := by decide +kernel
  have c13 : ClassCheck 2717 := by decide +kernel
  have c14 : ClassCheck 2718 := by decide +kernel
  have c15 : ClassCheck 2719 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b170 : PLift (I 2720 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2720 := by decide +kernel
  have c1 : ClassCheck 2721 := by decide +kernel
  have c2 : ClassCheck 2722 := by decide +kernel
  have c3 : ClassCheck 2723 := by decide +kernel
  have c4 : ClassCheck 2724 := by decide +kernel
  have c5 : ClassCheck 2725 := by decide +kernel
  have c6 : ClassCheck 2726 := by decide +kernel
  have c7 : ClassCheck 2727 := by decide +kernel
  have c8 : ClassCheck 2728 := by decide +kernel
  have c9 : ClassCheck 2729 := by decide +kernel
  have c10 : ClassCheck 2730 := by decide +kernel
  have c11 : ClassCheck 2731 := by decide +kernel
  have c12 : ClassCheck 2732 := by decide +kernel
  have c13 : ClassCheck 2733 := by decide +kernel
  have c14 : ClassCheck 2734 := by decide +kernel
  have c15 : ClassCheck 2735 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b171 : PLift (I 2736 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2736 := by decide +kernel
  have c1 : ClassCheck 2737 := by decide +kernel
  have c2 : ClassCheck 2738 := by decide +kernel
  have c3 : ClassCheck 2739 := by decide +kernel
  have c4 : ClassCheck 2740 := by decide +kernel
  have c5 : ClassCheck 2741 := by decide +kernel
  have c6 : ClassCheck 2742 := by decide +kernel
  have c7 : ClassCheck 2743 := by decide +kernel
  have c8 : ClassCheck 2744 := by decide +kernel
  have c9 : ClassCheck 2745 := by decide +kernel
  have c10 : ClassCheck 2746 := by decide +kernel
  have c11 : ClassCheck 2747 := by decide +kernel
  have c12 : ClassCheck 2748 := by decide +kernel
  have c13 : ClassCheck 2749 := by decide +kernel
  have c14 : ClassCheck 2750 := by decide +kernel
  have c15 : ClassCheck 2751 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b172 : PLift (I 2752 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2752 := by decide +kernel
  have c1 : ClassCheck 2753 := by decide +kernel
  have c2 : ClassCheck 2754 := by decide +kernel
  have c3 : ClassCheck 2755 := by decide +kernel
  have c4 : ClassCheck 2756 := by decide +kernel
  have c5 : ClassCheck 2757 := by decide +kernel
  have c6 : ClassCheck 2758 := by decide +kernel
  have c7 : ClassCheck 2759 := by decide +kernel
  have c8 : ClassCheck 2760 := by decide +kernel
  have c9 : ClassCheck 2761 := by decide +kernel
  have c10 : ClassCheck 2762 := by decide +kernel
  have c11 : ClassCheck 2763 := by decide +kernel
  have c12 : ClassCheck 2764 := by decide +kernel
  have c13 : ClassCheck 2765 := by decide +kernel
  have c14 : ClassCheck 2766 := by decide +kernel
  have c15 : ClassCheck 2767 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b173 : PLift (I 2768 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2768 := by decide +kernel
  have c1 : ClassCheck 2769 := by decide +kernel
  have c2 : ClassCheck 2770 := by decide +kernel
  have c3 : ClassCheck 2771 := by decide +kernel
  have c4 : ClassCheck 2772 := by decide +kernel
  have c5 : ClassCheck 2773 := by decide +kernel
  have c6 : ClassCheck 2774 := by decide +kernel
  have c7 : ClassCheck 2775 := by decide +kernel
  have c8 : ClassCheck 2776 := by decide +kernel
  have c9 : ClassCheck 2777 := by decide +kernel
  have c10 : ClassCheck 2778 := by decide +kernel
  have c11 : ClassCheck 2779 := by decide +kernel
  have c12 : ClassCheck 2780 := by decide +kernel
  have c13 : ClassCheck 2781 := by decide +kernel
  have c14 : ClassCheck 2782 := by decide +kernel
  have c15 : ClassCheck 2783 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b174 : PLift (I 2784 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2784 := by decide +kernel
  have c1 : ClassCheck 2785 := by decide +kernel
  have c2 : ClassCheck 2786 := by decide +kernel
  have c3 : ClassCheck 2787 := by decide +kernel
  have c4 : ClassCheck 2788 := by decide +kernel
  have c5 : ClassCheck 2789 := by decide +kernel
  have c6 : ClassCheck 2790 := by decide +kernel
  have c7 : ClassCheck 2791 := by decide +kernel
  have c8 : ClassCheck 2792 := by decide +kernel
  have c9 : ClassCheck 2793 := by decide +kernel
  have c10 : ClassCheck 2794 := by decide +kernel
  have c11 : ClassCheck 2795 := by decide +kernel
  have c12 : ClassCheck 2796 := by decide +kernel
  have c13 : ClassCheck 2797 := by decide +kernel
  have c14 : ClassCheck 2798 := by decide +kernel
  have c15 : ClassCheck 2799 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b175 : PLift (I 2800 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2800 := by decide +kernel
  have c1 : ClassCheck 2801 := by decide +kernel
  have c2 : ClassCheck 2802 := by decide +kernel
  have c3 : ClassCheck 2803 := by decide +kernel
  have c4 : ClassCheck 2804 := by decide +kernel
  have c5 : ClassCheck 2805 := by decide +kernel
  have c6 : ClassCheck 2806 := by decide +kernel
  have c7 : ClassCheck 2807 := by decide +kernel
  have c8 : ClassCheck 2808 := by decide +kernel
  have c9 : ClassCheck 2809 := by decide +kernel
  have c10 : ClassCheck 2810 := by decide +kernel
  have c11 : ClassCheck 2811 := by decide +kernel
  have c12 : ClassCheck 2812 := by decide +kernel
  have c13 : ClassCheck 2813 := by decide +kernel
  have c14 : ClassCheck 2814 := by decide +kernel
  have c15 : ClassCheck 2815 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b176 : PLift (I 2816 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2816 := by decide +kernel
  have c1 : ClassCheck 2817 := by decide +kernel
  have c2 : ClassCheck 2818 := by decide +kernel
  have c3 : ClassCheck 2819 := by decide +kernel
  have c4 : ClassCheck 2820 := by decide +kernel
  have c5 : ClassCheck 2821 := by decide +kernel
  have c6 : ClassCheck 2822 := by decide +kernel
  have c7 : ClassCheck 2823 := by decide +kernel
  have c8 : ClassCheck 2824 := by decide +kernel
  have c9 : ClassCheck 2825 := by decide +kernel
  have c10 : ClassCheck 2826 := by decide +kernel
  have c11 : ClassCheck 2827 := by decide +kernel
  have c12 : ClassCheck 2828 := by decide +kernel
  have c13 : ClassCheck 2829 := by decide +kernel
  have c14 : ClassCheck 2830 := by decide +kernel
  have c15 : ClassCheck 2831 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b177 : PLift (I 2832 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2832 := by decide +kernel
  have c1 : ClassCheck 2833 := by decide +kernel
  have c2 : ClassCheck 2834 := by decide +kernel
  have c3 : ClassCheck 2835 := by decide +kernel
  have c4 : ClassCheck 2836 := by decide +kernel
  have c5 : ClassCheck 2837 := by decide +kernel
  have c6 : ClassCheck 2838 := by decide +kernel
  have c7 : ClassCheck 2839 := by decide +kernel
  have c8 : ClassCheck 2840 := by decide +kernel
  have c9 : ClassCheck 2841 := by decide +kernel
  have c10 : ClassCheck 2842 := by decide +kernel
  have c11 : ClassCheck 2843 := by decide +kernel
  have c12 : ClassCheck 2844 := by decide +kernel
  have c13 : ClassCheck 2845 := by decide +kernel
  have c14 : ClassCheck 2846 := by decide +kernel
  have c15 : ClassCheck 2847 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b178 : PLift (I 2848 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2848 := by decide +kernel
  have c1 : ClassCheck 2849 := by decide +kernel
  have c2 : ClassCheck 2850 := by decide +kernel
  have c3 : ClassCheck 2851 := by decide +kernel
  have c4 : ClassCheck 2852 := by decide +kernel
  have c5 : ClassCheck 2853 := by decide +kernel
  have c6 : ClassCheck 2854 := by decide +kernel
  have c7 : ClassCheck 2855 := by decide +kernel
  have c8 : ClassCheck 2856 := by decide +kernel
  have c9 : ClassCheck 2857 := by decide +kernel
  have c10 : ClassCheck 2858 := by decide +kernel
  have c11 : ClassCheck 2859 := by decide +kernel
  have c12 : ClassCheck 2860 := by decide +kernel
  have c13 : ClassCheck 2861 := by decide +kernel
  have c14 : ClassCheck 2862 := by decide +kernel
  have c15 : ClassCheck 2863 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b179 : PLift (I 2864 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2864 := by decide +kernel
  have c1 : ClassCheck 2865 := by decide +kernel
  have c2 : ClassCheck 2866 := by decide +kernel
  have c3 : ClassCheck 2867 := by decide +kernel
  have c4 : ClassCheck 2868 := by decide +kernel
  have c5 : ClassCheck 2869 := by decide +kernel
  have c6 : ClassCheck 2870 := by decide +kernel
  have c7 : ClassCheck 2871 := by decide +kernel
  have c8 : ClassCheck 2872 := by decide +kernel
  have c9 : ClassCheck 2873 := by decide +kernel
  have c10 : ClassCheck 2874 := by decide +kernel
  have c11 : ClassCheck 2875 := by decide +kernel
  have c12 : ClassCheck 2876 := by decide +kernel
  have c13 : ClassCheck 2877 := by decide +kernel
  have c14 : ClassCheck 2878 := by decide +kernel
  have c15 : ClassCheck 2879 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b180 : PLift (I 2880 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2880 := by decide +kernel
  have c1 : ClassCheck 2881 := by decide +kernel
  have c2 : ClassCheck 2882 := by decide +kernel
  have c3 : ClassCheck 2883 := by decide +kernel
  have c4 : ClassCheck 2884 := by decide +kernel
  have c5 : ClassCheck 2885 := by decide +kernel
  have c6 : ClassCheck 2886 := by decide +kernel
  have c7 : ClassCheck 2887 := by decide +kernel
  have c8 : ClassCheck 2888 := by decide +kernel
  have c9 : ClassCheck 2889 := by decide +kernel
  have c10 : ClassCheck 2890 := by decide +kernel
  have c11 : ClassCheck 2891 := by decide +kernel
  have c12 : ClassCheck 2892 := by decide +kernel
  have c13 : ClassCheck 2893 := by decide +kernel
  have c14 : ClassCheck 2894 := by decide +kernel
  have c15 : ClassCheck 2895 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b181 : PLift (I 2896 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2896 := by decide +kernel
  have c1 : ClassCheck 2897 := by decide +kernel
  have c2 : ClassCheck 2898 := by decide +kernel
  have c3 : ClassCheck 2899 := by decide +kernel
  have c4 : ClassCheck 2900 := by decide +kernel
  have c5 : ClassCheck 2901 := by decide +kernel
  have c6 : ClassCheck 2902 := by decide +kernel
  have c7 : ClassCheck 2903 := by decide +kernel
  have c8 : ClassCheck 2904 := by decide +kernel
  have c9 : ClassCheck 2905 := by decide +kernel
  have c10 : ClassCheck 2906 := by decide +kernel
  have c11 : ClassCheck 2907 := by decide +kernel
  have c12 : ClassCheck 2908 := by decide +kernel
  have c13 : ClassCheck 2909 := by decide +kernel
  have c14 : ClassCheck 2910 := by decide +kernel
  have c15 : ClassCheck 2911 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b182 : PLift (I 2912 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2912 := by decide +kernel
  have c1 : ClassCheck 2913 := by decide +kernel
  have c2 : ClassCheck 2914 := by decide +kernel
  have c3 : ClassCheck 2915 := by decide +kernel
  have c4 : ClassCheck 2916 := by decide +kernel
  have c5 : ClassCheck 2917 := by decide +kernel
  have c6 : ClassCheck 2918 := by decide +kernel
  have c7 : ClassCheck 2919 := by decide +kernel
  have c8 : ClassCheck 2920 := by decide +kernel
  have c9 : ClassCheck 2921 := by decide +kernel
  have c10 : ClassCheck 2922 := by decide +kernel
  have c11 : ClassCheck 2923 := by decide +kernel
  have c12 : ClassCheck 2924 := by decide +kernel
  have c13 : ClassCheck 2925 := by decide +kernel
  have c14 : ClassCheck 2926 := by decide +kernel
  have c15 : ClassCheck 2927 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b183 : PLift (I 2928 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2928 := by decide +kernel
  have c1 : ClassCheck 2929 := by decide +kernel
  have c2 : ClassCheck 2930 := by decide +kernel
  have c3 : ClassCheck 2931 := by decide +kernel
  have c4 : ClassCheck 2932 := by decide +kernel
  have c5 : ClassCheck 2933 := by decide +kernel
  have c6 : ClassCheck 2934 := by decide +kernel
  have c7 : ClassCheck 2935 := by decide +kernel
  have c8 : ClassCheck 2936 := by decide +kernel
  have c9 : ClassCheck 2937 := by decide +kernel
  have c10 : ClassCheck 2938 := by decide +kernel
  have c11 : ClassCheck 2939 := by decide +kernel
  have c12 : ClassCheck 2940 := by decide +kernel
  have c13 : ClassCheck 2941 := by decide +kernel
  have c14 : ClassCheck 2942 := by decide +kernel
  have c15 : ClassCheck 2943 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b184 : PLift (I 2944 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2944 := by decide +kernel
  have c1 : ClassCheck 2945 := by decide +kernel
  have c2 : ClassCheck 2946 := by decide +kernel
  have c3 : ClassCheck 2947 := by decide +kernel
  have c4 : ClassCheck 2948 := by decide +kernel
  have c5 : ClassCheck 2949 := by decide +kernel
  have c6 : ClassCheck 2950 := by decide +kernel
  have c7 : ClassCheck 2951 := by decide +kernel
  have c8 : ClassCheck 2952 := by decide +kernel
  have c9 : ClassCheck 2953 := by decide +kernel
  have c10 : ClassCheck 2954 := by decide +kernel
  have c11 : ClassCheck 2955 := by decide +kernel
  have c12 : ClassCheck 2956 := by decide +kernel
  have c13 : ClassCheck 2957 := by decide +kernel
  have c14 : ClassCheck 2958 := by decide +kernel
  have c15 : ClassCheck 2959 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b185 : PLift (I 2960 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2960 := by decide +kernel
  have c1 : ClassCheck 2961 := by decide +kernel
  have c2 : ClassCheck 2962 := by decide +kernel
  have c3 : ClassCheck 2963 := by decide +kernel
  have c4 : ClassCheck 2964 := by decide +kernel
  have c5 : ClassCheck 2965 := by decide +kernel
  have c6 : ClassCheck 2966 := by decide +kernel
  have c7 : ClassCheck 2967 := by decide +kernel
  have c8 : ClassCheck 2968 := by decide +kernel
  have c9 : ClassCheck 2969 := by decide +kernel
  have c10 : ClassCheck 2970 := by decide +kernel
  have c11 : ClassCheck 2971 := by decide +kernel
  have c12 : ClassCheck 2972 := by decide +kernel
  have c13 : ClassCheck 2973 := by decide +kernel
  have c14 : ClassCheck 2974 := by decide +kernel
  have c15 : ClassCheck 2975 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b186 : PLift (I 2976 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2976 := by decide +kernel
  have c1 : ClassCheck 2977 := by decide +kernel
  have c2 : ClassCheck 2978 := by decide +kernel
  have c3 : ClassCheck 2979 := by decide +kernel
  have c4 : ClassCheck 2980 := by decide +kernel
  have c5 : ClassCheck 2981 := by decide +kernel
  have c6 : ClassCheck 2982 := by decide +kernel
  have c7 : ClassCheck 2983 := by decide +kernel
  have c8 : ClassCheck 2984 := by decide +kernel
  have c9 : ClassCheck 2985 := by decide +kernel
  have c10 : ClassCheck 2986 := by decide +kernel
  have c11 : ClassCheck 2987 := by decide +kernel
  have c12 : ClassCheck 2988 := by decide +kernel
  have c13 : ClassCheck 2989 := by decide +kernel
  have c14 : ClassCheck 2990 := by decide +kernel
  have c15 : ClassCheck 2991 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b187 : PLift (I 2992 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 2992 := by decide +kernel
  have c1 : ClassCheck 2993 := by decide +kernel
  have c2 : ClassCheck 2994 := by decide +kernel
  have c3 : ClassCheck 2995 := by decide +kernel
  have c4 : ClassCheck 2996 := by decide +kernel
  have c5 : ClassCheck 2997 := by decide +kernel
  have c6 : ClassCheck 2998 := by decide +kernel
  have c7 : ClassCheck 2999 := by decide +kernel
  have c8 : ClassCheck 3000 := by decide +kernel
  have c9 : ClassCheck 3001 := by decide +kernel
  have c10 : ClassCheck 3002 := by decide +kernel
  have c11 : ClassCheck 3003 := by decide +kernel
  have c12 : ClassCheck 3004 := by decide +kernel
  have c13 : ClassCheck 3005 := by decide +kernel
  have c14 : ClassCheck 3006 := by decide +kernel
  have c15 : ClassCheck 3007 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b188 : PLift (I 3008 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3008 := by decide +kernel
  have c1 : ClassCheck 3009 := by decide +kernel
  have c2 : ClassCheck 3010 := by decide +kernel
  have c3 : ClassCheck 3011 := by decide +kernel
  have c4 : ClassCheck 3012 := by decide +kernel
  have c5 : ClassCheck 3013 := by decide +kernel
  have c6 : ClassCheck 3014 := by decide +kernel
  have c7 : ClassCheck 3015 := by decide +kernel
  have c8 : ClassCheck 3016 := by decide +kernel
  have c9 : ClassCheck 3017 := by decide +kernel
  have c10 : ClassCheck 3018 := by decide +kernel
  have c11 : ClassCheck 3019 := by decide +kernel
  have c12 : ClassCheck 3020 := by decide +kernel
  have c13 : ClassCheck 3021 := by decide +kernel
  have c14 : ClassCheck 3022 := by decide +kernel
  have c15 : ClassCheck 3023 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b189 : PLift (I 3024 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3024 := by decide +kernel
  have c1 : ClassCheck 3025 := by decide +kernel
  have c2 : ClassCheck 3026 := by decide +kernel
  have c3 : ClassCheck 3027 := by decide +kernel
  have c4 : ClassCheck 3028 := by decide +kernel
  have c5 : ClassCheck 3029 := by decide +kernel
  have c6 : ClassCheck 3030 := by decide +kernel
  have c7 : ClassCheck 3031 := by decide +kernel
  have c8 : ClassCheck 3032 := by decide +kernel
  have c9 : ClassCheck 3033 := by decide +kernel
  have c10 : ClassCheck 3034 := by decide +kernel
  have c11 : ClassCheck 3035 := by decide +kernel
  have c12 : ClassCheck 3036 := by decide +kernel
  have c13 : ClassCheck 3037 := by decide +kernel
  have c14 : ClassCheck 3038 := by decide +kernel
  have c15 : ClassCheck 3039 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b190 : PLift (I 3040 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3040 := by decide +kernel
  have c1 : ClassCheck 3041 := by decide +kernel
  have c2 : ClassCheck 3042 := by decide +kernel
  have c3 : ClassCheck 3043 := by decide +kernel
  have c4 : ClassCheck 3044 := by decide +kernel
  have c5 : ClassCheck 3045 := by decide +kernel
  have c6 : ClassCheck 3046 := by decide +kernel
  have c7 : ClassCheck 3047 := by decide +kernel
  have c8 : ClassCheck 3048 := by decide +kernel
  have c9 : ClassCheck 3049 := by decide +kernel
  have c10 : ClassCheck 3050 := by decide +kernel
  have c11 : ClassCheck 3051 := by decide +kernel
  have c12 : ClassCheck 3052 := by decide +kernel
  have c13 : ClassCheck 3053 := by decide +kernel
  have c14 : ClassCheck 3054 := by decide +kernel
  have c15 : ClassCheck 3055 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b191 : PLift (I 3056 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3056 := by decide +kernel
  have c1 : ClassCheck 3057 := by decide +kernel
  have c2 : ClassCheck 3058 := by decide +kernel
  have c3 : ClassCheck 3059 := by decide +kernel
  have c4 : ClassCheck 3060 := by decide +kernel
  have c5 : ClassCheck 3061 := by decide +kernel
  have c6 : ClassCheck 3062 := by decide +kernel
  have c7 : ClassCheck 3063 := by decide +kernel
  have c8 : ClassCheck 3064 := by decide +kernel
  have c9 : ClassCheck 3065 := by decide +kernel
  have c10 : ClassCheck 3066 := by decide +kernel
  have c11 : ClassCheck 3067 := by decide +kernel
  have c12 : ClassCheck 3068 := by decide +kernel
  have c13 : ClassCheck 3069 := by decide +kernel
  have c14 : ClassCheck 3070 := by decide +kernel
  have c15 : ClassCheck 3071 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b192 : PLift (I 3072 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3072 := by decide +kernel
  have c1 : ClassCheck 3073 := by decide +kernel
  have c2 : ClassCheck 3074 := by decide +kernel
  have c3 : ClassCheck 3075 := by decide +kernel
  have c4 : ClassCheck 3076 := by decide +kernel
  have c5 : ClassCheck 3077 := by decide +kernel
  have c6 : ClassCheck 3078 := by decide +kernel
  have c7 : ClassCheck 3079 := by decide +kernel
  have c8 : ClassCheck 3080 := by decide +kernel
  have c9 : ClassCheck 3081 := by decide +kernel
  have c10 : ClassCheck 3082 := by decide +kernel
  have c11 : ClassCheck 3083 := by decide +kernel
  have c12 : ClassCheck 3084 := by decide +kernel
  have c13 : ClassCheck 3085 := by decide +kernel
  have c14 : ClassCheck 3086 := by decide +kernel
  have c15 : ClassCheck 3087 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b193 : PLift (I 3088 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3088 := by decide +kernel
  have c1 : ClassCheck 3089 := by decide +kernel
  have c2 : ClassCheck 3090 := by decide +kernel
  have c3 : ClassCheck 3091 := by decide +kernel
  have c4 : ClassCheck 3092 := by decide +kernel
  have c5 : ClassCheck 3093 := by decide +kernel
  have c6 : ClassCheck 3094 := by decide +kernel
  have c7 : ClassCheck 3095 := by decide +kernel
  have c8 : ClassCheck 3096 := by decide +kernel
  have c9 : ClassCheck 3097 := by decide +kernel
  have c10 : ClassCheck 3098 := by decide +kernel
  have c11 : ClassCheck 3099 := by decide +kernel
  have c12 : ClassCheck 3100 := by decide +kernel
  have c13 : ClassCheck 3101 := by decide +kernel
  have c14 : ClassCheck 3102 := by decide +kernel
  have c15 : ClassCheck 3103 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b194 : PLift (I 3104 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3104 := by decide +kernel
  have c1 : ClassCheck 3105 := by decide +kernel
  have c2 : ClassCheck 3106 := by decide +kernel
  have c3 : ClassCheck 3107 := by decide +kernel
  have c4 : ClassCheck 3108 := by decide +kernel
  have c5 : ClassCheck 3109 := by decide +kernel
  have c6 : ClassCheck 3110 := by decide +kernel
  have c7 : ClassCheck 3111 := by decide +kernel
  have c8 : ClassCheck 3112 := by decide +kernel
  have c9 : ClassCheck 3113 := by decide +kernel
  have c10 : ClassCheck 3114 := by decide +kernel
  have c11 : ClassCheck 3115 := by decide +kernel
  have c12 : ClassCheck 3116 := by decide +kernel
  have c13 : ClassCheck 3117 := by decide +kernel
  have c14 : ClassCheck 3118 := by decide +kernel
  have c15 : ClassCheck 3119 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b195 : PLift (I 3120 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3120 := by decide +kernel
  have c1 : ClassCheck 3121 := by decide +kernel
  have c2 : ClassCheck 3122 := by decide +kernel
  have c3 : ClassCheck 3123 := by decide +kernel
  have c4 : ClassCheck 3124 := by decide +kernel
  have c5 : ClassCheck 3125 := by decide +kernel
  have c6 : ClassCheck 3126 := by decide +kernel
  have c7 : ClassCheck 3127 := by decide +kernel
  have c8 : ClassCheck 3128 := by decide +kernel
  have c9 : ClassCheck 3129 := by decide +kernel
  have c10 : ClassCheck 3130 := by decide +kernel
  have c11 : ClassCheck 3131 := by decide +kernel
  have c12 : ClassCheck 3132 := by decide +kernel
  have c13 : ClassCheck 3133 := by decide +kernel
  have c14 : ClassCheck 3134 := by decide +kernel
  have c15 : ClassCheck 3135 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b196 : PLift (I 3136 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3136 := by decide +kernel
  have c1 : ClassCheck 3137 := by decide +kernel
  have c2 : ClassCheck 3138 := by decide +kernel
  have c3 : ClassCheck 3139 := by decide +kernel
  have c4 : ClassCheck 3140 := by decide +kernel
  have c5 : ClassCheck 3141 := by decide +kernel
  have c6 : ClassCheck 3142 := by decide +kernel
  have c7 : ClassCheck 3143 := by decide +kernel
  have c8 : ClassCheck 3144 := by decide +kernel
  have c9 : ClassCheck 3145 := by decide +kernel
  have c10 : ClassCheck 3146 := by decide +kernel
  have c11 : ClassCheck 3147 := by decide +kernel
  have c12 : ClassCheck 3148 := by decide +kernel
  have c13 : ClassCheck 3149 := by decide +kernel
  have c14 : ClassCheck 3150 := by decide +kernel
  have c15 : ClassCheck 3151 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b197 : PLift (I 3152 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3152 := by decide +kernel
  have c1 : ClassCheck 3153 := by decide +kernel
  have c2 : ClassCheck 3154 := by decide +kernel
  have c3 : ClassCheck 3155 := by decide +kernel
  have c4 : ClassCheck 3156 := by decide +kernel
  have c5 : ClassCheck 3157 := by decide +kernel
  have c6 : ClassCheck 3158 := by decide +kernel
  have c7 : ClassCheck 3159 := by decide +kernel
  have c8 : ClassCheck 3160 := by decide +kernel
  have c9 : ClassCheck 3161 := by decide +kernel
  have c10 : ClassCheck 3162 := by decide +kernel
  have c11 : ClassCheck 3163 := by decide +kernel
  have c12 : ClassCheck 3164 := by decide +kernel
  have c13 : ClassCheck 3165 := by decide +kernel
  have c14 : ClassCheck 3166 := by decide +kernel
  have c15 : ClassCheck 3167 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b198 : PLift (I 3168 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3168 := by decide +kernel
  have c1 : ClassCheck 3169 := by decide +kernel
  have c2 : ClassCheck 3170 := by decide +kernel
  have c3 : ClassCheck 3171 := by decide +kernel
  have c4 : ClassCheck 3172 := by decide +kernel
  have c5 : ClassCheck 3173 := by decide +kernel
  have c6 : ClassCheck 3174 := by decide +kernel
  have c7 : ClassCheck 3175 := by decide +kernel
  have c8 : ClassCheck 3176 := by decide +kernel
  have c9 : ClassCheck 3177 := by decide +kernel
  have c10 : ClassCheck 3178 := by decide +kernel
  have c11 : ClassCheck 3179 := by decide +kernel
  have c12 : ClassCheck 3180 := by decide +kernel
  have c13 : ClassCheck 3181 := by decide +kernel
  have c14 : ClassCheck 3182 := by decide +kernel
  have c15 : ClassCheck 3183 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b199 : PLift (I 3184 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3184 := by decide +kernel
  have c1 : ClassCheck 3185 := by decide +kernel
  have c2 : ClassCheck 3186 := by decide +kernel
  have c3 : ClassCheck 3187 := by decide +kernel
  have c4 : ClassCheck 3188 := by decide +kernel
  have c5 : ClassCheck 3189 := by decide +kernel
  have c6 : ClassCheck 3190 := by decide +kernel
  have c7 : ClassCheck 3191 := by decide +kernel
  have c8 : ClassCheck 3192 := by decide +kernel
  have c9 : ClassCheck 3193 := by decide +kernel
  have c10 : ClassCheck 3194 := by decide +kernel
  have c11 : ClassCheck 3195 := by decide +kernel
  have c12 : ClassCheck 3196 := by decide +kernel
  have c13 : ClassCheck 3197 := by decide +kernel
  have c14 : ClassCheck 3198 := by decide +kernel
  have c15 : ClassCheck 3199 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b200 : PLift (I 3200 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3200 := by decide +kernel
  have c1 : ClassCheck 3201 := by decide +kernel
  have c2 : ClassCheck 3202 := by decide +kernel
  have c3 : ClassCheck 3203 := by decide +kernel
  have c4 : ClassCheck 3204 := by decide +kernel
  have c5 : ClassCheck 3205 := by decide +kernel
  have c6 : ClassCheck 3206 := by decide +kernel
  have c7 : ClassCheck 3207 := by decide +kernel
  have c8 : ClassCheck 3208 := by decide +kernel
  have c9 : ClassCheck 3209 := by decide +kernel
  have c10 : ClassCheck 3210 := by decide +kernel
  have c11 : ClassCheck 3211 := by decide +kernel
  have c12 : ClassCheck 3212 := by decide +kernel
  have c13 : ClassCheck 3213 := by decide +kernel
  have c14 : ClassCheck 3214 := by decide +kernel
  have c15 : ClassCheck 3215 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b201 : PLift (I 3216 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3216 := by decide +kernel
  have c1 : ClassCheck 3217 := by decide +kernel
  have c2 : ClassCheck 3218 := by decide +kernel
  have c3 : ClassCheck 3219 := by decide +kernel
  have c4 : ClassCheck 3220 := by decide +kernel
  have c5 : ClassCheck 3221 := by decide +kernel
  have c6 : ClassCheck 3222 := by decide +kernel
  have c7 : ClassCheck 3223 := by decide +kernel
  have c8 : ClassCheck 3224 := by decide +kernel
  have c9 : ClassCheck 3225 := by decide +kernel
  have c10 : ClassCheck 3226 := by decide +kernel
  have c11 : ClassCheck 3227 := by decide +kernel
  have c12 : ClassCheck 3228 := by decide +kernel
  have c13 : ClassCheck 3229 := by decide +kernel
  have c14 : ClassCheck 3230 := by decide +kernel
  have c15 : ClassCheck 3231 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b202 : PLift (I 3232 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3232 := by decide +kernel
  have c1 : ClassCheck 3233 := by decide +kernel
  have c2 : ClassCheck 3234 := by decide +kernel
  have c3 : ClassCheck 3235 := by decide +kernel
  have c4 : ClassCheck 3236 := by decide +kernel
  have c5 : ClassCheck 3237 := by decide +kernel
  have c6 : ClassCheck 3238 := by decide +kernel
  have c7 : ClassCheck 3239 := by decide +kernel
  have c8 : ClassCheck 3240 := by decide +kernel
  have c9 : ClassCheck 3241 := by decide +kernel
  have c10 : ClassCheck 3242 := by decide +kernel
  have c11 : ClassCheck 3243 := by decide +kernel
  have c12 : ClassCheck 3244 := by decide +kernel
  have c13 : ClassCheck 3245 := by decide +kernel
  have c14 : ClassCheck 3246 := by decide +kernel
  have c15 : ClassCheck 3247 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b203 : PLift (I 3248 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3248 := by decide +kernel
  have c1 : ClassCheck 3249 := by decide +kernel
  have c2 : ClassCheck 3250 := by decide +kernel
  have c3 : ClassCheck 3251 := by decide +kernel
  have c4 : ClassCheck 3252 := by decide +kernel
  have c5 : ClassCheck 3253 := by decide +kernel
  have c6 : ClassCheck 3254 := by decide +kernel
  have c7 : ClassCheck 3255 := by decide +kernel
  have c8 : ClassCheck 3256 := by decide +kernel
  have c9 : ClassCheck 3257 := by decide +kernel
  have c10 : ClassCheck 3258 := by decide +kernel
  have c11 : ClassCheck 3259 := by decide +kernel
  have c12 : ClassCheck 3260 := by decide +kernel
  have c13 : ClassCheck 3261 := by decide +kernel
  have c14 : ClassCheck 3262 := by decide +kernel
  have c15 : ClassCheck 3263 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b204 : PLift (I 3264 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3264 := by decide +kernel
  have c1 : ClassCheck 3265 := by decide +kernel
  have c2 : ClassCheck 3266 := by decide +kernel
  have c3 : ClassCheck 3267 := by decide +kernel
  have c4 : ClassCheck 3268 := by decide +kernel
  have c5 : ClassCheck 3269 := by decide +kernel
  have c6 : ClassCheck 3270 := by decide +kernel
  have c7 : ClassCheck 3271 := by decide +kernel
  have c8 : ClassCheck 3272 := by decide +kernel
  have c9 : ClassCheck 3273 := by decide +kernel
  have c10 : ClassCheck 3274 := by decide +kernel
  have c11 : ClassCheck 3275 := by decide +kernel
  have c12 : ClassCheck 3276 := by decide +kernel
  have c13 : ClassCheck 3277 := by decide +kernel
  have c14 : ClassCheck 3278 := by decide +kernel
  have c15 : ClassCheck 3279 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b205 : PLift (I 3280 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3280 := by decide +kernel
  have c1 : ClassCheck 3281 := by decide +kernel
  have c2 : ClassCheck 3282 := by decide +kernel
  have c3 : ClassCheck 3283 := by decide +kernel
  have c4 : ClassCheck 3284 := by decide +kernel
  have c5 : ClassCheck 3285 := by decide +kernel
  have c6 : ClassCheck 3286 := by decide +kernel
  have c7 : ClassCheck 3287 := by decide +kernel
  have c8 : ClassCheck 3288 := by decide +kernel
  have c9 : ClassCheck 3289 := by decide +kernel
  have c10 : ClassCheck 3290 := by decide +kernel
  have c11 : ClassCheck 3291 := by decide +kernel
  have c12 : ClassCheck 3292 := by decide +kernel
  have c13 : ClassCheck 3293 := by decide +kernel
  have c14 : ClassCheck 3294 := by decide +kernel
  have c15 : ClassCheck 3295 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b206 : PLift (I 3296 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3296 := by decide +kernel
  have c1 : ClassCheck 3297 := by decide +kernel
  have c2 : ClassCheck 3298 := by decide +kernel
  have c3 : ClassCheck 3299 := by decide +kernel
  have c4 : ClassCheck 3300 := by decide +kernel
  have c5 : ClassCheck 3301 := by decide +kernel
  have c6 : ClassCheck 3302 := by decide +kernel
  have c7 : ClassCheck 3303 := by decide +kernel
  have c8 : ClassCheck 3304 := by decide +kernel
  have c9 : ClassCheck 3305 := by decide +kernel
  have c10 : ClassCheck 3306 := by decide +kernel
  have c11 : ClassCheck 3307 := by decide +kernel
  have c12 : ClassCheck 3308 := by decide +kernel
  have c13 : ClassCheck 3309 := by decide +kernel
  have c14 : ClassCheck 3310 := by decide +kernel
  have c15 : ClassCheck 3311 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b207 : PLift (I 3312 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3312 := by decide +kernel
  have c1 : ClassCheck 3313 := by decide +kernel
  have c2 : ClassCheck 3314 := by decide +kernel
  have c3 : ClassCheck 3315 := by decide +kernel
  have c4 : ClassCheck 3316 := by decide +kernel
  have c5 : ClassCheck 3317 := by decide +kernel
  have c6 : ClassCheck 3318 := by decide +kernel
  have c7 : ClassCheck 3319 := by decide +kernel
  have c8 : ClassCheck 3320 := by decide +kernel
  have c9 : ClassCheck 3321 := by decide +kernel
  have c10 : ClassCheck 3322 := by decide +kernel
  have c11 : ClassCheck 3323 := by decide +kernel
  have c12 : ClassCheck 3324 := by decide +kernel
  have c13 : ClassCheck 3325 := by decide +kernel
  have c14 : ClassCheck 3326 := by decide +kernel
  have c15 : ClassCheck 3327 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b208 : PLift (I 3328 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3328 := by decide +kernel
  have c1 : ClassCheck 3329 := by decide +kernel
  have c2 : ClassCheck 3330 := by decide +kernel
  have c3 : ClassCheck 3331 := by decide +kernel
  have c4 : ClassCheck 3332 := by decide +kernel
  have c5 : ClassCheck 3333 := by decide +kernel
  have c6 : ClassCheck 3334 := by decide +kernel
  have c7 : ClassCheck 3335 := by decide +kernel
  have c8 : ClassCheck 3336 := by decide +kernel
  have c9 : ClassCheck 3337 := by decide +kernel
  have c10 : ClassCheck 3338 := by decide +kernel
  have c11 : ClassCheck 3339 := by decide +kernel
  have c12 : ClassCheck 3340 := by decide +kernel
  have c13 : ClassCheck 3341 := by decide +kernel
  have c14 : ClassCheck 3342 := by decide +kernel
  have c15 : ClassCheck 3343 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b209 : PLift (I 3344 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3344 := by decide +kernel
  have c1 : ClassCheck 3345 := by decide +kernel
  have c2 : ClassCheck 3346 := by decide +kernel
  have c3 : ClassCheck 3347 := by decide +kernel
  have c4 : ClassCheck 3348 := by decide +kernel
  have c5 : ClassCheck 3349 := by decide +kernel
  have c6 : ClassCheck 3350 := by decide +kernel
  have c7 : ClassCheck 3351 := by decide +kernel
  have c8 : ClassCheck 3352 := by decide +kernel
  have c9 : ClassCheck 3353 := by decide +kernel
  have c10 : ClassCheck 3354 := by decide +kernel
  have c11 : ClassCheck 3355 := by decide +kernel
  have c12 : ClassCheck 3356 := by decide +kernel
  have c13 : ClassCheck 3357 := by decide +kernel
  have c14 : ClassCheck 3358 := by decide +kernel
  have c15 : ClassCheck 3359 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b210 : PLift (I 3360 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3360 := by decide +kernel
  have c1 : ClassCheck 3361 := by decide +kernel
  have c2 : ClassCheck 3362 := by decide +kernel
  have c3 : ClassCheck 3363 := by decide +kernel
  have c4 : ClassCheck 3364 := by decide +kernel
  have c5 : ClassCheck 3365 := by decide +kernel
  have c6 : ClassCheck 3366 := by decide +kernel
  have c7 : ClassCheck 3367 := by decide +kernel
  have c8 : ClassCheck 3368 := by decide +kernel
  have c9 : ClassCheck 3369 := by decide +kernel
  have c10 : ClassCheck 3370 := by decide +kernel
  have c11 : ClassCheck 3371 := by decide +kernel
  have c12 : ClassCheck 3372 := by decide +kernel
  have c13 : ClassCheck 3373 := by decide +kernel
  have c14 : ClassCheck 3374 := by decide +kernel
  have c15 : ClassCheck 3375 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b211 : PLift (I 3376 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3376 := by decide +kernel
  have c1 : ClassCheck 3377 := by decide +kernel
  have c2 : ClassCheck 3378 := by decide +kernel
  have c3 : ClassCheck 3379 := by decide +kernel
  have c4 : ClassCheck 3380 := by decide +kernel
  have c5 : ClassCheck 3381 := by decide +kernel
  have c6 : ClassCheck 3382 := by decide +kernel
  have c7 : ClassCheck 3383 := by decide +kernel
  have c8 : ClassCheck 3384 := by decide +kernel
  have c9 : ClassCheck 3385 := by decide +kernel
  have c10 : ClassCheck 3386 := by decide +kernel
  have c11 : ClassCheck 3387 := by decide +kernel
  have c12 : ClassCheck 3388 := by decide +kernel
  have c13 : ClassCheck 3389 := by decide +kernel
  have c14 : ClassCheck 3390 := by decide +kernel
  have c15 : ClassCheck 3391 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b212 : PLift (I 3392 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3392 := by decide +kernel
  have c1 : ClassCheck 3393 := by decide +kernel
  have c2 : ClassCheck 3394 := by decide +kernel
  have c3 : ClassCheck 3395 := by decide +kernel
  have c4 : ClassCheck 3396 := by decide +kernel
  have c5 : ClassCheck 3397 := by decide +kernel
  have c6 : ClassCheck 3398 := by decide +kernel
  have c7 : ClassCheck 3399 := by decide +kernel
  have c8 : ClassCheck 3400 := by decide +kernel
  have c9 : ClassCheck 3401 := by decide +kernel
  have c10 : ClassCheck 3402 := by decide +kernel
  have c11 : ClassCheck 3403 := by decide +kernel
  have c12 : ClassCheck 3404 := by decide +kernel
  have c13 : ClassCheck 3405 := by decide +kernel
  have c14 : ClassCheck 3406 := by decide +kernel
  have c15 : ClassCheck 3407 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b213 : PLift (I 3408 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3408 := by decide +kernel
  have c1 : ClassCheck 3409 := by decide +kernel
  have c2 : ClassCheck 3410 := by decide +kernel
  have c3 : ClassCheck 3411 := by decide +kernel
  have c4 : ClassCheck 3412 := by decide +kernel
  have c5 : ClassCheck 3413 := by decide +kernel
  have c6 : ClassCheck 3414 := by decide +kernel
  have c7 : ClassCheck 3415 := by decide +kernel
  have c8 : ClassCheck 3416 := by decide +kernel
  have c9 : ClassCheck 3417 := by decide +kernel
  have c10 : ClassCheck 3418 := by decide +kernel
  have c11 : ClassCheck 3419 := by decide +kernel
  have c12 : ClassCheck 3420 := by decide +kernel
  have c13 : ClassCheck 3421 := by decide +kernel
  have c14 : ClassCheck 3422 := by decide +kernel
  have c15 : ClassCheck 3423 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b214 : PLift (I 3424 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3424 := by decide +kernel
  have c1 : ClassCheck 3425 := by decide +kernel
  have c2 : ClassCheck 3426 := by decide +kernel
  have c3 : ClassCheck 3427 := by decide +kernel
  have c4 : ClassCheck 3428 := by decide +kernel
  have c5 : ClassCheck 3429 := by decide +kernel
  have c6 : ClassCheck 3430 := by decide +kernel
  have c7 : ClassCheck 3431 := by decide +kernel
  have c8 : ClassCheck 3432 := by decide +kernel
  have c9 : ClassCheck 3433 := by decide +kernel
  have c10 : ClassCheck 3434 := by decide +kernel
  have c11 : ClassCheck 3435 := by decide +kernel
  have c12 : ClassCheck 3436 := by decide +kernel
  have c13 : ClassCheck 3437 := by decide +kernel
  have c14 : ClassCheck 3438 := by decide +kernel
  have c15 : ClassCheck 3439 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b215 : PLift (I 3440 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3440 := by decide +kernel
  have c1 : ClassCheck 3441 := by decide +kernel
  have c2 : ClassCheck 3442 := by decide +kernel
  have c3 : ClassCheck 3443 := by decide +kernel
  have c4 : ClassCheck 3444 := by decide +kernel
  have c5 : ClassCheck 3445 := by decide +kernel
  have c6 : ClassCheck 3446 := by decide +kernel
  have c7 : ClassCheck 3447 := by decide +kernel
  have c8 : ClassCheck 3448 := by decide +kernel
  have c9 : ClassCheck 3449 := by decide +kernel
  have c10 : ClassCheck 3450 := by decide +kernel
  have c11 : ClassCheck 3451 := by decide +kernel
  have c12 : ClassCheck 3452 := by decide +kernel
  have c13 : ClassCheck 3453 := by decide +kernel
  have c14 : ClassCheck 3454 := by decide +kernel
  have c15 : ClassCheck 3455 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b216 : PLift (I 3456 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3456 := by decide +kernel
  have c1 : ClassCheck 3457 := by decide +kernel
  have c2 : ClassCheck 3458 := by decide +kernel
  have c3 : ClassCheck 3459 := by decide +kernel
  have c4 : ClassCheck 3460 := by decide +kernel
  have c5 : ClassCheck 3461 := by decide +kernel
  have c6 : ClassCheck 3462 := by decide +kernel
  have c7 : ClassCheck 3463 := by decide +kernel
  have c8 : ClassCheck 3464 := by decide +kernel
  have c9 : ClassCheck 3465 := by decide +kernel
  have c10 : ClassCheck 3466 := by decide +kernel
  have c11 : ClassCheck 3467 := by decide +kernel
  have c12 : ClassCheck 3468 := by decide +kernel
  have c13 : ClassCheck 3469 := by decide +kernel
  have c14 : ClassCheck 3470 := by decide +kernel
  have c15 : ClassCheck 3471 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b217 : PLift (I 3472 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3472 := by decide +kernel
  have c1 : ClassCheck 3473 := by decide +kernel
  have c2 : ClassCheck 3474 := by decide +kernel
  have c3 : ClassCheck 3475 := by decide +kernel
  have c4 : ClassCheck 3476 := by decide +kernel
  have c5 : ClassCheck 3477 := by decide +kernel
  have c6 : ClassCheck 3478 := by decide +kernel
  have c7 : ClassCheck 3479 := by decide +kernel
  have c8 : ClassCheck 3480 := by decide +kernel
  have c9 : ClassCheck 3481 := by decide +kernel
  have c10 : ClassCheck 3482 := by decide +kernel
  have c11 : ClassCheck 3483 := by decide +kernel
  have c12 : ClassCheck 3484 := by decide +kernel
  have c13 : ClassCheck 3485 := by decide +kernel
  have c14 : ClassCheck 3486 := by decide +kernel
  have c15 : ClassCheck 3487 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b218 : PLift (I 3488 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3488 := by decide +kernel
  have c1 : ClassCheck 3489 := by decide +kernel
  have c2 : ClassCheck 3490 := by decide +kernel
  have c3 : ClassCheck 3491 := by decide +kernel
  have c4 : ClassCheck 3492 := by decide +kernel
  have c5 : ClassCheck 3493 := by decide +kernel
  have c6 : ClassCheck 3494 := by decide +kernel
  have c7 : ClassCheck 3495 := by decide +kernel
  have c8 : ClassCheck 3496 := by decide +kernel
  have c9 : ClassCheck 3497 := by decide +kernel
  have c10 : ClassCheck 3498 := by decide +kernel
  have c11 : ClassCheck 3499 := by decide +kernel
  have c12 : ClassCheck 3500 := by decide +kernel
  have c13 : ClassCheck 3501 := by decide +kernel
  have c14 : ClassCheck 3502 := by decide +kernel
  have c15 : ClassCheck 3503 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b219 : PLift (I 3504 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3504 := by decide +kernel
  have c1 : ClassCheck 3505 := by decide +kernel
  have c2 : ClassCheck 3506 := by decide +kernel
  have c3 : ClassCheck 3507 := by decide +kernel
  have c4 : ClassCheck 3508 := by decide +kernel
  have c5 : ClassCheck 3509 := by decide +kernel
  have c6 : ClassCheck 3510 := by decide +kernel
  have c7 : ClassCheck 3511 := by decide +kernel
  have c8 : ClassCheck 3512 := by decide +kernel
  have c9 : ClassCheck 3513 := by decide +kernel
  have c10 : ClassCheck 3514 := by decide +kernel
  have c11 : ClassCheck 3515 := by decide +kernel
  have c12 : ClassCheck 3516 := by decide +kernel
  have c13 : ClassCheck 3517 := by decide +kernel
  have c14 : ClassCheck 3518 := by decide +kernel
  have c15 : ClassCheck 3519 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b220 : PLift (I 3520 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3520 := by decide +kernel
  have c1 : ClassCheck 3521 := by decide +kernel
  have c2 : ClassCheck 3522 := by decide +kernel
  have c3 : ClassCheck 3523 := by decide +kernel
  have c4 : ClassCheck 3524 := by decide +kernel
  have c5 : ClassCheck 3525 := by decide +kernel
  have c6 : ClassCheck 3526 := by decide +kernel
  have c7 : ClassCheck 3527 := by decide +kernel
  have c8 : ClassCheck 3528 := by decide +kernel
  have c9 : ClassCheck 3529 := by decide +kernel
  have c10 : ClassCheck 3530 := by decide +kernel
  have c11 : ClassCheck 3531 := by decide +kernel
  have c12 : ClassCheck 3532 := by decide +kernel
  have c13 : ClassCheck 3533 := by decide +kernel
  have c14 : ClassCheck 3534 := by decide +kernel
  have c15 : ClassCheck 3535 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b221 : PLift (I 3536 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3536 := by decide +kernel
  have c1 : ClassCheck 3537 := by decide +kernel
  have c2 : ClassCheck 3538 := by decide +kernel
  have c3 : ClassCheck 3539 := by decide +kernel
  have c4 : ClassCheck 3540 := by decide +kernel
  have c5 : ClassCheck 3541 := by decide +kernel
  have c6 : ClassCheck 3542 := by decide +kernel
  have c7 : ClassCheck 3543 := by decide +kernel
  have c8 : ClassCheck 3544 := by decide +kernel
  have c9 : ClassCheck 3545 := by decide +kernel
  have c10 : ClassCheck 3546 := by decide +kernel
  have c11 : ClassCheck 3547 := by decide +kernel
  have c12 : ClassCheck 3548 := by decide +kernel
  have c13 : ClassCheck 3549 := by decide +kernel
  have c14 : ClassCheck 3550 := by decide +kernel
  have c15 : ClassCheck 3551 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b222 : PLift (I 3552 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3552 := by decide +kernel
  have c1 : ClassCheck 3553 := by decide +kernel
  have c2 : ClassCheck 3554 := by decide +kernel
  have c3 : ClassCheck 3555 := by decide +kernel
  have c4 : ClassCheck 3556 := by decide +kernel
  have c5 : ClassCheck 3557 := by decide +kernel
  have c6 : ClassCheck 3558 := by decide +kernel
  have c7 : ClassCheck 3559 := by decide +kernel
  have c8 : ClassCheck 3560 := by decide +kernel
  have c9 : ClassCheck 3561 := by decide +kernel
  have c10 : ClassCheck 3562 := by decide +kernel
  have c11 : ClassCheck 3563 := by decide +kernel
  have c12 : ClassCheck 3564 := by decide +kernel
  have c13 : ClassCheck 3565 := by decide +kernel
  have c14 : ClassCheck 3566 := by decide +kernel
  have c15 : ClassCheck 3567 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b223 : PLift (I 3568 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3568 := by decide +kernel
  have c1 : ClassCheck 3569 := by decide +kernel
  have c2 : ClassCheck 3570 := by decide +kernel
  have c3 : ClassCheck 3571 := by decide +kernel
  have c4 : ClassCheck 3572 := by decide +kernel
  have c5 : ClassCheck 3573 := by decide +kernel
  have c6 : ClassCheck 3574 := by decide +kernel
  have c7 : ClassCheck 3575 := by decide +kernel
  have c8 : ClassCheck 3576 := by decide +kernel
  have c9 : ClassCheck 3577 := by decide +kernel
  have c10 : ClassCheck 3578 := by decide +kernel
  have c11 : ClassCheck 3579 := by decide +kernel
  have c12 : ClassCheck 3580 := by decide +kernel
  have c13 : ClassCheck 3581 := by decide +kernel
  have c14 : ClassCheck 3582 := by decide +kernel
  have c15 : ClassCheck 3583 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b224 : PLift (I 3584 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3584 := by decide +kernel
  have c1 : ClassCheck 3585 := by decide +kernel
  have c2 : ClassCheck 3586 := by decide +kernel
  have c3 : ClassCheck 3587 := by decide +kernel
  have c4 : ClassCheck 3588 := by decide +kernel
  have c5 : ClassCheck 3589 := by decide +kernel
  have c6 : ClassCheck 3590 := by decide +kernel
  have c7 : ClassCheck 3591 := by decide +kernel
  have c8 : ClassCheck 3592 := by decide +kernel
  have c9 : ClassCheck 3593 := by decide +kernel
  have c10 : ClassCheck 3594 := by decide +kernel
  have c11 : ClassCheck 3595 := by decide +kernel
  have c12 : ClassCheck 3596 := by decide +kernel
  have c13 : ClassCheck 3597 := by decide +kernel
  have c14 : ClassCheck 3598 := by decide +kernel
  have c15 : ClassCheck 3599 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b225 : PLift (I 3600 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3600 := by decide +kernel
  have c1 : ClassCheck 3601 := by decide +kernel
  have c2 : ClassCheck 3602 := by decide +kernel
  have c3 : ClassCheck 3603 := by decide +kernel
  have c4 : ClassCheck 3604 := by decide +kernel
  have c5 : ClassCheck 3605 := by decide +kernel
  have c6 : ClassCheck 3606 := by decide +kernel
  have c7 : ClassCheck 3607 := by decide +kernel
  have c8 : ClassCheck 3608 := by decide +kernel
  have c9 : ClassCheck 3609 := by decide +kernel
  have c10 : ClassCheck 3610 := by decide +kernel
  have c11 : ClassCheck 3611 := by decide +kernel
  have c12 : ClassCheck 3612 := by decide +kernel
  have c13 : ClassCheck 3613 := by decide +kernel
  have c14 : ClassCheck 3614 := by decide +kernel
  have c15 : ClassCheck 3615 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b226 : PLift (I 3616 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3616 := by decide +kernel
  have c1 : ClassCheck 3617 := by decide +kernel
  have c2 : ClassCheck 3618 := by decide +kernel
  have c3 : ClassCheck 3619 := by decide +kernel
  have c4 : ClassCheck 3620 := by decide +kernel
  have c5 : ClassCheck 3621 := by decide +kernel
  have c6 : ClassCheck 3622 := by decide +kernel
  have c7 : ClassCheck 3623 := by decide +kernel
  have c8 : ClassCheck 3624 := by decide +kernel
  have c9 : ClassCheck 3625 := by decide +kernel
  have c10 : ClassCheck 3626 := by decide +kernel
  have c11 : ClassCheck 3627 := by decide +kernel
  have c12 : ClassCheck 3628 := by decide +kernel
  have c13 : ClassCheck 3629 := by decide +kernel
  have c14 : ClassCheck 3630 := by decide +kernel
  have c15 : ClassCheck 3631 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b227 : PLift (I 3632 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3632 := by decide +kernel
  have c1 : ClassCheck 3633 := by decide +kernel
  have c2 : ClassCheck 3634 := by decide +kernel
  have c3 : ClassCheck 3635 := by decide +kernel
  have c4 : ClassCheck 3636 := by decide +kernel
  have c5 : ClassCheck 3637 := by decide +kernel
  have c6 : ClassCheck 3638 := by decide +kernel
  have c7 : ClassCheck 3639 := by decide +kernel
  have c8 : ClassCheck 3640 := by decide +kernel
  have c9 : ClassCheck 3641 := by decide +kernel
  have c10 : ClassCheck 3642 := by decide +kernel
  have c11 : ClassCheck 3643 := by decide +kernel
  have c12 : ClassCheck 3644 := by decide +kernel
  have c13 : ClassCheck 3645 := by decide +kernel
  have c14 : ClassCheck 3646 := by decide +kernel
  have c15 : ClassCheck 3647 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b228 : PLift (I 3648 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3648 := by decide +kernel
  have c1 : ClassCheck 3649 := by decide +kernel
  have c2 : ClassCheck 3650 := by decide +kernel
  have c3 : ClassCheck 3651 := by decide +kernel
  have c4 : ClassCheck 3652 := by decide +kernel
  have c5 : ClassCheck 3653 := by decide +kernel
  have c6 : ClassCheck 3654 := by decide +kernel
  have c7 : ClassCheck 3655 := by decide +kernel
  have c8 : ClassCheck 3656 := by decide +kernel
  have c9 : ClassCheck 3657 := by decide +kernel
  have c10 : ClassCheck 3658 := by decide +kernel
  have c11 : ClassCheck 3659 := by decide +kernel
  have c12 : ClassCheck 3660 := by decide +kernel
  have c13 : ClassCheck 3661 := by decide +kernel
  have c14 : ClassCheck 3662 := by decide +kernel
  have c15 : ClassCheck 3663 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b229 : PLift (I 3664 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3664 := by decide +kernel
  have c1 : ClassCheck 3665 := by decide +kernel
  have c2 : ClassCheck 3666 := by decide +kernel
  have c3 : ClassCheck 3667 := by decide +kernel
  have c4 : ClassCheck 3668 := by decide +kernel
  have c5 : ClassCheck 3669 := by decide +kernel
  have c6 : ClassCheck 3670 := by decide +kernel
  have c7 : ClassCheck 3671 := by decide +kernel
  have c8 : ClassCheck 3672 := by decide +kernel
  have c9 : ClassCheck 3673 := by decide +kernel
  have c10 : ClassCheck 3674 := by decide +kernel
  have c11 : ClassCheck 3675 := by decide +kernel
  have c12 : ClassCheck 3676 := by decide +kernel
  have c13 : ClassCheck 3677 := by decide +kernel
  have c14 : ClassCheck 3678 := by decide +kernel
  have c15 : ClassCheck 3679 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b230 : PLift (I 3680 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3680 := by decide +kernel
  have c1 : ClassCheck 3681 := by decide +kernel
  have c2 : ClassCheck 3682 := by decide +kernel
  have c3 : ClassCheck 3683 := by decide +kernel
  have c4 : ClassCheck 3684 := by decide +kernel
  have c5 : ClassCheck 3685 := by decide +kernel
  have c6 : ClassCheck 3686 := by decide +kernel
  have c7 : ClassCheck 3687 := by decide +kernel
  have c8 : ClassCheck 3688 := by decide +kernel
  have c9 : ClassCheck 3689 := by decide +kernel
  have c10 : ClassCheck 3690 := by decide +kernel
  have c11 : ClassCheck 3691 := by decide +kernel
  have c12 : ClassCheck 3692 := by decide +kernel
  have c13 : ClassCheck 3693 := by decide +kernel
  have c14 : ClassCheck 3694 := by decide +kernel
  have c15 : ClassCheck 3695 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b231 : PLift (I 3696 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3696 := by decide +kernel
  have c1 : ClassCheck 3697 := by decide +kernel
  have c2 : ClassCheck 3698 := by decide +kernel
  have c3 : ClassCheck 3699 := by decide +kernel
  have c4 : ClassCheck 3700 := by decide +kernel
  have c5 : ClassCheck 3701 := by decide +kernel
  have c6 : ClassCheck 3702 := by decide +kernel
  have c7 : ClassCheck 3703 := by decide +kernel
  have c8 : ClassCheck 3704 := by decide +kernel
  have c9 : ClassCheck 3705 := by decide +kernel
  have c10 : ClassCheck 3706 := by decide +kernel
  have c11 : ClassCheck 3707 := by decide +kernel
  have c12 : ClassCheck 3708 := by decide +kernel
  have c13 : ClassCheck 3709 := by decide +kernel
  have c14 : ClassCheck 3710 := by decide +kernel
  have c15 : ClassCheck 3711 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b232 : PLift (I 3712 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3712 := by decide +kernel
  have c1 : ClassCheck 3713 := by decide +kernel
  have c2 : ClassCheck 3714 := by decide +kernel
  have c3 : ClassCheck 3715 := by decide +kernel
  have c4 : ClassCheck 3716 := by decide +kernel
  have c5 : ClassCheck 3717 := by decide +kernel
  have c6 : ClassCheck 3718 := by decide +kernel
  have c7 : ClassCheck 3719 := by decide +kernel
  have c8 : ClassCheck 3720 := by decide +kernel
  have c9 : ClassCheck 3721 := by decide +kernel
  have c10 : ClassCheck 3722 := by decide +kernel
  have c11 : ClassCheck 3723 := by decide +kernel
  have c12 : ClassCheck 3724 := by decide +kernel
  have c13 : ClassCheck 3725 := by decide +kernel
  have c14 : ClassCheck 3726 := by decide +kernel
  have c15 : ClassCheck 3727 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b233 : PLift (I 3728 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3728 := by decide +kernel
  have c1 : ClassCheck 3729 := by decide +kernel
  have c2 : ClassCheck 3730 := by decide +kernel
  have c3 : ClassCheck 3731 := by decide +kernel
  have c4 : ClassCheck 3732 := by decide +kernel
  have c5 : ClassCheck 3733 := by decide +kernel
  have c6 : ClassCheck 3734 := by decide +kernel
  have c7 : ClassCheck 3735 := by decide +kernel
  have c8 : ClassCheck 3736 := by decide +kernel
  have c9 : ClassCheck 3737 := by decide +kernel
  have c10 : ClassCheck 3738 := by decide +kernel
  have c11 : ClassCheck 3739 := by decide +kernel
  have c12 : ClassCheck 3740 := by decide +kernel
  have c13 : ClassCheck 3741 := by decide +kernel
  have c14 : ClassCheck 3742 := by decide +kernel
  have c15 : ClassCheck 3743 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b234 : PLift (I 3744 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3744 := by decide +kernel
  have c1 : ClassCheck 3745 := by decide +kernel
  have c2 : ClassCheck 3746 := by decide +kernel
  have c3 : ClassCheck 3747 := by decide +kernel
  have c4 : ClassCheck 3748 := by decide +kernel
  have c5 : ClassCheck 3749 := by decide +kernel
  have c6 : ClassCheck 3750 := by decide +kernel
  have c7 : ClassCheck 3751 := by decide +kernel
  have c8 : ClassCheck 3752 := by decide +kernel
  have c9 : ClassCheck 3753 := by decide +kernel
  have c10 : ClassCheck 3754 := by decide +kernel
  have c11 : ClassCheck 3755 := by decide +kernel
  have c12 : ClassCheck 3756 := by decide +kernel
  have c13 : ClassCheck 3757 := by decide +kernel
  have c14 : ClassCheck 3758 := by decide +kernel
  have c15 : ClassCheck 3759 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b235 : PLift (I 3760 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3760 := by decide +kernel
  have c1 : ClassCheck 3761 := by decide +kernel
  have c2 : ClassCheck 3762 := by decide +kernel
  have c3 : ClassCheck 3763 := by decide +kernel
  have c4 : ClassCheck 3764 := by decide +kernel
  have c5 : ClassCheck 3765 := by decide +kernel
  have c6 : ClassCheck 3766 := by decide +kernel
  have c7 : ClassCheck 3767 := by decide +kernel
  have c8 : ClassCheck 3768 := by decide +kernel
  have c9 : ClassCheck 3769 := by decide +kernel
  have c10 : ClassCheck 3770 := by decide +kernel
  have c11 : ClassCheck 3771 := by decide +kernel
  have c12 : ClassCheck 3772 := by decide +kernel
  have c13 : ClassCheck 3773 := by decide +kernel
  have c14 : ClassCheck 3774 := by decide +kernel
  have c15 : ClassCheck 3775 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b236 : PLift (I 3776 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3776 := by decide +kernel
  have c1 : ClassCheck 3777 := by decide +kernel
  have c2 : ClassCheck 3778 := by decide +kernel
  have c3 : ClassCheck 3779 := by decide +kernel
  have c4 : ClassCheck 3780 := by decide +kernel
  have c5 : ClassCheck 3781 := by decide +kernel
  have c6 : ClassCheck 3782 := by decide +kernel
  have c7 : ClassCheck 3783 := by decide +kernel
  have c8 : ClassCheck 3784 := by decide +kernel
  have c9 : ClassCheck 3785 := by decide +kernel
  have c10 : ClassCheck 3786 := by decide +kernel
  have c11 : ClassCheck 3787 := by decide +kernel
  have c12 : ClassCheck 3788 := by decide +kernel
  have c13 : ClassCheck 3789 := by decide +kernel
  have c14 : ClassCheck 3790 := by decide +kernel
  have c15 : ClassCheck 3791 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b237 : PLift (I 3792 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3792 := by decide +kernel
  have c1 : ClassCheck 3793 := by decide +kernel
  have c2 : ClassCheck 3794 := by decide +kernel
  have c3 : ClassCheck 3795 := by decide +kernel
  have c4 : ClassCheck 3796 := by decide +kernel
  have c5 : ClassCheck 3797 := by decide +kernel
  have c6 : ClassCheck 3798 := by decide +kernel
  have c7 : ClassCheck 3799 := by decide +kernel
  have c8 : ClassCheck 3800 := by decide +kernel
  have c9 : ClassCheck 3801 := by decide +kernel
  have c10 : ClassCheck 3802 := by decide +kernel
  have c11 : ClassCheck 3803 := by decide +kernel
  have c12 : ClassCheck 3804 := by decide +kernel
  have c13 : ClassCheck 3805 := by decide +kernel
  have c14 : ClassCheck 3806 := by decide +kernel
  have c15 : ClassCheck 3807 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b238 : PLift (I 3808 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3808 := by decide +kernel
  have c1 : ClassCheck 3809 := by decide +kernel
  have c2 : ClassCheck 3810 := by decide +kernel
  have c3 : ClassCheck 3811 := by decide +kernel
  have c4 : ClassCheck 3812 := by decide +kernel
  have c5 : ClassCheck 3813 := by decide +kernel
  have c6 : ClassCheck 3814 := by decide +kernel
  have c7 : ClassCheck 3815 := by decide +kernel
  have c8 : ClassCheck 3816 := by decide +kernel
  have c9 : ClassCheck 3817 := by decide +kernel
  have c10 : ClassCheck 3818 := by decide +kernel
  have c11 : ClassCheck 3819 := by decide +kernel
  have c12 : ClassCheck 3820 := by decide +kernel
  have c13 : ClassCheck 3821 := by decide +kernel
  have c14 : ClassCheck 3822 := by decide +kernel
  have c15 : ClassCheck 3823 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b239 : PLift (I 3824 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3824 := by decide +kernel
  have c1 : ClassCheck 3825 := by decide +kernel
  have c2 : ClassCheck 3826 := by decide +kernel
  have c3 : ClassCheck 3827 := by decide +kernel
  have c4 : ClassCheck 3828 := by decide +kernel
  have c5 : ClassCheck 3829 := by decide +kernel
  have c6 : ClassCheck 3830 := by decide +kernel
  have c7 : ClassCheck 3831 := by decide +kernel
  have c8 : ClassCheck 3832 := by decide +kernel
  have c9 : ClassCheck 3833 := by decide +kernel
  have c10 : ClassCheck 3834 := by decide +kernel
  have c11 : ClassCheck 3835 := by decide +kernel
  have c12 : ClassCheck 3836 := by decide +kernel
  have c13 : ClassCheck 3837 := by decide +kernel
  have c14 : ClassCheck 3838 := by decide +kernel
  have c15 : ClassCheck 3839 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b240 : PLift (I 3840 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3840 := by decide +kernel
  have c1 : ClassCheck 3841 := by decide +kernel
  have c2 : ClassCheck 3842 := by decide +kernel
  have c3 : ClassCheck 3843 := by decide +kernel
  have c4 : ClassCheck 3844 := by decide +kernel
  have c5 : ClassCheck 3845 := by decide +kernel
  have c6 : ClassCheck 3846 := by decide +kernel
  have c7 : ClassCheck 3847 := by decide +kernel
  have c8 : ClassCheck 3848 := by decide +kernel
  have c9 : ClassCheck 3849 := by decide +kernel
  have c10 : ClassCheck 3850 := by decide +kernel
  have c11 : ClassCheck 3851 := by decide +kernel
  have c12 : ClassCheck 3852 := by decide +kernel
  have c13 : ClassCheck 3853 := by decide +kernel
  have c14 : ClassCheck 3854 := by decide +kernel
  have c15 : ClassCheck 3855 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b241 : PLift (I 3856 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3856 := by decide +kernel
  have c1 : ClassCheck 3857 := by decide +kernel
  have c2 : ClassCheck 3858 := by decide +kernel
  have c3 : ClassCheck 3859 := by decide +kernel
  have c4 : ClassCheck 3860 := by decide +kernel
  have c5 : ClassCheck 3861 := by decide +kernel
  have c6 : ClassCheck 3862 := by decide +kernel
  have c7 : ClassCheck 3863 := by decide +kernel
  have c8 : ClassCheck 3864 := by decide +kernel
  have c9 : ClassCheck 3865 := by decide +kernel
  have c10 : ClassCheck 3866 := by decide +kernel
  have c11 : ClassCheck 3867 := by decide +kernel
  have c12 : ClassCheck 3868 := by decide +kernel
  have c13 : ClassCheck 3869 := by decide +kernel
  have c14 : ClassCheck 3870 := by decide +kernel
  have c15 : ClassCheck 3871 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b242 : PLift (I 3872 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3872 := by decide +kernel
  have c1 : ClassCheck 3873 := by decide +kernel
  have c2 : ClassCheck 3874 := by decide +kernel
  have c3 : ClassCheck 3875 := by decide +kernel
  have c4 : ClassCheck 3876 := by decide +kernel
  have c5 : ClassCheck 3877 := by decide +kernel
  have c6 : ClassCheck 3878 := by decide +kernel
  have c7 : ClassCheck 3879 := by decide +kernel
  have c8 : ClassCheck 3880 := by decide +kernel
  have c9 : ClassCheck 3881 := by decide +kernel
  have c10 : ClassCheck 3882 := by decide +kernel
  have c11 : ClassCheck 3883 := by decide +kernel
  have c12 : ClassCheck 3884 := by decide +kernel
  have c13 : ClassCheck 3885 := by decide +kernel
  have c14 : ClassCheck 3886 := by decide +kernel
  have c15 : ClassCheck 3887 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b243 : PLift (I 3888 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3888 := by decide +kernel
  have c1 : ClassCheck 3889 := by decide +kernel
  have c2 : ClassCheck 3890 := by decide +kernel
  have c3 : ClassCheck 3891 := by decide +kernel
  have c4 : ClassCheck 3892 := by decide +kernel
  have c5 : ClassCheck 3893 := by decide +kernel
  have c6 : ClassCheck 3894 := by decide +kernel
  have c7 : ClassCheck 3895 := by decide +kernel
  have c8 : ClassCheck 3896 := by decide +kernel
  have c9 : ClassCheck 3897 := by decide +kernel
  have c10 : ClassCheck 3898 := by decide +kernel
  have c11 : ClassCheck 3899 := by decide +kernel
  have c12 : ClassCheck 3900 := by decide +kernel
  have c13 : ClassCheck 3901 := by decide +kernel
  have c14 : ClassCheck 3902 := by decide +kernel
  have c15 : ClassCheck 3903 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b244 : PLift (I 3904 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3904 := by decide +kernel
  have c1 : ClassCheck 3905 := by decide +kernel
  have c2 : ClassCheck 3906 := by decide +kernel
  have c3 : ClassCheck 3907 := by decide +kernel
  have c4 : ClassCheck 3908 := by decide +kernel
  have c5 : ClassCheck 3909 := by decide +kernel
  have c6 : ClassCheck 3910 := by decide +kernel
  have c7 : ClassCheck 3911 := by decide +kernel
  have c8 : ClassCheck 3912 := by decide +kernel
  have c9 : ClassCheck 3913 := by decide +kernel
  have c10 : ClassCheck 3914 := by decide +kernel
  have c11 : ClassCheck 3915 := by decide +kernel
  have c12 : ClassCheck 3916 := by decide +kernel
  have c13 : ClassCheck 3917 := by decide +kernel
  have c14 : ClassCheck 3918 := by decide +kernel
  have c15 : ClassCheck 3919 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b245 : PLift (I 3920 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3920 := by decide +kernel
  have c1 : ClassCheck 3921 := by decide +kernel
  have c2 : ClassCheck 3922 := by decide +kernel
  have c3 : ClassCheck 3923 := by decide +kernel
  have c4 : ClassCheck 3924 := by decide +kernel
  have c5 : ClassCheck 3925 := by decide +kernel
  have c6 : ClassCheck 3926 := by decide +kernel
  have c7 : ClassCheck 3927 := by decide +kernel
  have c8 : ClassCheck 3928 := by decide +kernel
  have c9 : ClassCheck 3929 := by decide +kernel
  have c10 : ClassCheck 3930 := by decide +kernel
  have c11 : ClassCheck 3931 := by decide +kernel
  have c12 : ClassCheck 3932 := by decide +kernel
  have c13 : ClassCheck 3933 := by decide +kernel
  have c14 : ClassCheck 3934 := by decide +kernel
  have c15 : ClassCheck 3935 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b246 : PLift (I 3936 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3936 := by decide +kernel
  have c1 : ClassCheck 3937 := by decide +kernel
  have c2 : ClassCheck 3938 := by decide +kernel
  have c3 : ClassCheck 3939 := by decide +kernel
  have c4 : ClassCheck 3940 := by decide +kernel
  have c5 : ClassCheck 3941 := by decide +kernel
  have c6 : ClassCheck 3942 := by decide +kernel
  have c7 : ClassCheck 3943 := by decide +kernel
  have c8 : ClassCheck 3944 := by decide +kernel
  have c9 : ClassCheck 3945 := by decide +kernel
  have c10 : ClassCheck 3946 := by decide +kernel
  have c11 : ClassCheck 3947 := by decide +kernel
  have c12 : ClassCheck 3948 := by decide +kernel
  have c13 : ClassCheck 3949 := by decide +kernel
  have c14 : ClassCheck 3950 := by decide +kernel
  have c15 : ClassCheck 3951 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b247 : PLift (I 3952 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3952 := by decide +kernel
  have c1 : ClassCheck 3953 := by decide +kernel
  have c2 : ClassCheck 3954 := by decide +kernel
  have c3 : ClassCheck 3955 := by decide +kernel
  have c4 : ClassCheck 3956 := by decide +kernel
  have c5 : ClassCheck 3957 := by decide +kernel
  have c6 : ClassCheck 3958 := by decide +kernel
  have c7 : ClassCheck 3959 := by decide +kernel
  have c8 : ClassCheck 3960 := by decide +kernel
  have c9 : ClassCheck 3961 := by decide +kernel
  have c10 : ClassCheck 3962 := by decide +kernel
  have c11 : ClassCheck 3963 := by decide +kernel
  have c12 : ClassCheck 3964 := by decide +kernel
  have c13 : ClassCheck 3965 := by decide +kernel
  have c14 : ClassCheck 3966 := by decide +kernel
  have c15 : ClassCheck 3967 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b248 : PLift (I 3968 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3968 := by decide +kernel
  have c1 : ClassCheck 3969 := by decide +kernel
  have c2 : ClassCheck 3970 := by decide +kernel
  have c3 : ClassCheck 3971 := by decide +kernel
  have c4 : ClassCheck 3972 := by decide +kernel
  have c5 : ClassCheck 3973 := by decide +kernel
  have c6 : ClassCheck 3974 := by decide +kernel
  have c7 : ClassCheck 3975 := by decide +kernel
  have c8 : ClassCheck 3976 := by decide +kernel
  have c9 : ClassCheck 3977 := by decide +kernel
  have c10 : ClassCheck 3978 := by decide +kernel
  have c11 : ClassCheck 3979 := by decide +kernel
  have c12 : ClassCheck 3980 := by decide +kernel
  have c13 : ClassCheck 3981 := by decide +kernel
  have c14 : ClassCheck 3982 := by decide +kernel
  have c15 : ClassCheck 3983 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b249 : PLift (I 3984 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 3984 := by decide +kernel
  have c1 : ClassCheck 3985 := by decide +kernel
  have c2 : ClassCheck 3986 := by decide +kernel
  have c3 : ClassCheck 3987 := by decide +kernel
  have c4 : ClassCheck 3988 := by decide +kernel
  have c5 : ClassCheck 3989 := by decide +kernel
  have c6 : ClassCheck 3990 := by decide +kernel
  have c7 : ClassCheck 3991 := by decide +kernel
  have c8 : ClassCheck 3992 := by decide +kernel
  have c9 : ClassCheck 3993 := by decide +kernel
  have c10 : ClassCheck 3994 := by decide +kernel
  have c11 : ClassCheck 3995 := by decide +kernel
  have c12 : ClassCheck 3996 := by decide +kernel
  have c13 : ClassCheck 3997 := by decide +kernel
  have c14 : ClassCheck 3998 := by decide +kernel
  have c15 : ClassCheck 3999 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b250 : PLift (I 4000 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 4000 := by decide +kernel
  have c1 : ClassCheck 4001 := by decide +kernel
  have c2 : ClassCheck 4002 := by decide +kernel
  have c3 : ClassCheck 4003 := by decide +kernel
  have c4 : ClassCheck 4004 := by decide +kernel
  have c5 : ClassCheck 4005 := by decide +kernel
  have c6 : ClassCheck 4006 := by decide +kernel
  have c7 : ClassCheck 4007 := by decide +kernel
  have c8 : ClassCheck 4008 := by decide +kernel
  have c9 : ClassCheck 4009 := by decide +kernel
  have c10 : ClassCheck 4010 := by decide +kernel
  have c11 : ClassCheck 4011 := by decide +kernel
  have c12 : ClassCheck 4012 := by decide +kernel
  have c13 : ClassCheck 4013 := by decide +kernel
  have c14 : ClassCheck 4014 := by decide +kernel
  have c15 : ClassCheck 4015 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b251 : PLift (I 4016 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 4016 := by decide +kernel
  have c1 : ClassCheck 4017 := by decide +kernel
  have c2 : ClassCheck 4018 := by decide +kernel
  have c3 : ClassCheck 4019 := by decide +kernel
  have c4 : ClassCheck 4020 := by decide +kernel
  have c5 : ClassCheck 4021 := by decide +kernel
  have c6 : ClassCheck 4022 := by decide +kernel
  have c7 : ClassCheck 4023 := by decide +kernel
  have c8 : ClassCheck 4024 := by decide +kernel
  have c9 : ClassCheck 4025 := by decide +kernel
  have c10 : ClassCheck 4026 := by decide +kernel
  have c11 : ClassCheck 4027 := by decide +kernel
  have c12 : ClassCheck 4028 := by decide +kernel
  have c13 : ClassCheck 4029 := by decide +kernel
  have c14 : ClassCheck 4030 := by decide +kernel
  have c15 : ClassCheck 4031 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b252 : PLift (I 4032 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 4032 := by decide +kernel
  have c1 : ClassCheck 4033 := by decide +kernel
  have c2 : ClassCheck 4034 := by decide +kernel
  have c3 : ClassCheck 4035 := by decide +kernel
  have c4 : ClassCheck 4036 := by decide +kernel
  have c5 : ClassCheck 4037 := by decide +kernel
  have c6 : ClassCheck 4038 := by decide +kernel
  have c7 : ClassCheck 4039 := by decide +kernel
  have c8 : ClassCheck 4040 := by decide +kernel
  have c9 : ClassCheck 4041 := by decide +kernel
  have c10 : ClassCheck 4042 := by decide +kernel
  have c11 : ClassCheck 4043 := by decide +kernel
  have c12 : ClassCheck 4044 := by decide +kernel
  have c13 : ClassCheck 4045 := by decide +kernel
  have c14 : ClassCheck 4046 := by decide +kernel
  have c15 : ClassCheck 4047 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b253 : PLift (I 4048 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 4048 := by decide +kernel
  have c1 : ClassCheck 4049 := by decide +kernel
  have c2 : ClassCheck 4050 := by decide +kernel
  have c3 : ClassCheck 4051 := by decide +kernel
  have c4 : ClassCheck 4052 := by decide +kernel
  have c5 : ClassCheck 4053 := by decide +kernel
  have c6 : ClassCheck 4054 := by decide +kernel
  have c7 : ClassCheck 4055 := by decide +kernel
  have c8 : ClassCheck 4056 := by decide +kernel
  have c9 : ClassCheck 4057 := by decide +kernel
  have c10 : ClassCheck 4058 := by decide +kernel
  have c11 : ClassCheck 4059 := by decide +kernel
  have c12 : ClassCheck 4060 := by decide +kernel
  have c13 : ClassCheck 4061 := by decide +kernel
  have c14 : ClassCheck 4062 := by decide +kernel
  have c15 : ClassCheck 4063 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b254 : PLift (I 4064 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 4064 := by decide +kernel
  have c1 : ClassCheck 4065 := by decide +kernel
  have c2 : ClassCheck 4066 := by decide +kernel
  have c3 : ClassCheck 4067 := by decide +kernel
  have c4 : ClassCheck 4068 := by decide +kernel
  have c5 : ClassCheck 4069 := by decide +kernel
  have c6 : ClassCheck 4070 := by decide +kernel
  have c7 : ClassCheck 4071 := by decide +kernel
  have c8 : ClassCheck 4072 := by decide +kernel
  have c9 : ClassCheck 4073 := by decide +kernel
  have c10 : ClassCheck 4074 := by decide +kernel
  have c11 : ClassCheck 4075 := by decide +kernel
  have c12 : ClassCheck 4076 := by decide +kernel
  have c13 : ClassCheck 4077 := by decide +kernel
  have c14 : ClassCheck 4078 := by decide +kernel
  have c15 : ClassCheck 4079 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def b255 : PLift (I 4080 16) := by
  refine ⟨?_⟩
  have c0 : ClassCheck 4080 := by decide +kernel
  have c1 : ClassCheck 4081 := by decide +kernel
  have c2 : ClassCheck 4082 := by decide +kernel
  have c3 : ClassCheck 4083 := by decide +kernel
  have c4 : ClassCheck 4084 := by decide +kernel
  have c5 : ClassCheck 4085 := by decide +kernel
  have c6 : ClassCheck 4086 := by decide +kernel
  have c7 : ClassCheck 4087 := by decide +kernel
  have c8 : ClassCheck 4088 := by decide +kernel
  have c9 : ClassCheck 4089 := by decide +kernel
  have c10 : ClassCheck 4090 := by decide +kernel
  have c11 : ClassCheck 4091 := by decide +kernel
  have c12 : ClassCheck 4092 := by decide +kernel
  have c13 : ClassCheck 4093 := by decide +kernel
  have c14 : ClassCheck 4094 := by decide +kernel
  have c15 : ClassCheck 4095 := by decide +kernel
  exact (J (J (J (J (S c0) (S c1)) (J (S c2) (S c3))) (J (J (S c4) (S c5)) (J (S c6) (S c7)))) (J (J (J (S c8) (S c9)) (J (S c10) (S c11))) (J (J (S c12) (S c13)) (J (S c14) (S c15)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem classes_checked (i : Fin 4096) : ClassCheck i.val := by
  have hfull : I 0 4096 :=
    (J (J (J (J (J (J (J (J (b0.down) (b1.down)) (J (b2.down) (b3.down))) (J (J (b4.down) (b5.down)) (J (b6.down) (b7.down)))) (J (J (J (b8.down) (b9.down)) (J (b10.down) (b11.down))) (J (J (b12.down) (b13.down)) (J (b14.down) (b15.down))))) (J (J (J (J (b16.down) (b17.down)) (J (b18.down) (b19.down))) (J (J (b20.down) (b21.down)) (J (b22.down) (b23.down)))) (J (J (J (b24.down) (b25.down)) (J (b26.down) (b27.down))) (J (J (b28.down) (b29.down)) (J (b30.down) (b31.down)))))) (J (J (J (J (J (b32.down) (b33.down)) (J (b34.down) (b35.down))) (J (J (b36.down) (b37.down)) (J (b38.down) (b39.down)))) (J (J (J (b40.down) (b41.down)) (J (b42.down) (b43.down))) (J (J (b44.down) (b45.down)) (J (b46.down) (b47.down))))) (J (J (J (J (b48.down) (b49.down)) (J (b50.down) (b51.down))) (J (J (b52.down) (b53.down)) (J (b54.down) (b55.down)))) (J (J (J (b56.down) (b57.down)) (J (b58.down) (b59.down))) (J (J (b60.down) (b61.down)) (J (b62.down) (b63.down))))))) (J (J (J (J (J (J (b64.down) (b65.down)) (J (b66.down) (b67.down))) (J (J (b68.down) (b69.down)) (J (b70.down) (b71.down)))) (J (J (J (b72.down) (b73.down)) (J (b74.down) (b75.down))) (J (J (b76.down) (b77.down)) (J (b78.down) (b79.down))))) (J (J (J (J (b80.down) (b81.down)) (J (b82.down) (b83.down))) (J (J (b84.down) (b85.down)) (J (b86.down) (b87.down)))) (J (J (J (b88.down) (b89.down)) (J (b90.down) (b91.down))) (J (J (b92.down) (b93.down)) (J (b94.down) (b95.down)))))) (J (J (J (J (J (b96.down) (b97.down)) (J (b98.down) (b99.down))) (J (J (b100.down) (b101.down)) (J (b102.down) (b103.down)))) (J (J (J (b104.down) (b105.down)) (J (b106.down) (b107.down))) (J (J (b108.down) (b109.down)) (J (b110.down) (b111.down))))) (J (J (J (J (b112.down) (b113.down)) (J (b114.down) (b115.down))) (J (J (b116.down) (b117.down)) (J (b118.down) (b119.down)))) (J (J (J (b120.down) (b121.down)) (J (b122.down) (b123.down))) (J (J (b124.down) (b125.down)) (J (b126.down) (b127.down)))))))) (J (J (J (J (J (J (J (b128.down) (b129.down)) (J (b130.down) (b131.down))) (J (J (b132.down) (b133.down)) (J (b134.down) (b135.down)))) (J (J (J (b136.down) (b137.down)) (J (b138.down) (b139.down))) (J (J (b140.down) (b141.down)) (J (b142.down) (b143.down))))) (J (J (J (J (b144.down) (b145.down)) (J (b146.down) (b147.down))) (J (J (b148.down) (b149.down)) (J (b150.down) (b151.down)))) (J (J (J (b152.down) (b153.down)) (J (b154.down) (b155.down))) (J (J (b156.down) (b157.down)) (J (b158.down) (b159.down)))))) (J (J (J (J (J (b160.down) (b161.down)) (J (b162.down) (b163.down))) (J (J (b164.down) (b165.down)) (J (b166.down) (b167.down)))) (J (J (J (b168.down) (b169.down)) (J (b170.down) (b171.down))) (J (J (b172.down) (b173.down)) (J (b174.down) (b175.down))))) (J (J (J (J (b176.down) (b177.down)) (J (b178.down) (b179.down))) (J (J (b180.down) (b181.down)) (J (b182.down) (b183.down)))) (J (J (J (b184.down) (b185.down)) (J (b186.down) (b187.down))) (J (J (b188.down) (b189.down)) (J (b190.down) (b191.down))))))) (J (J (J (J (J (J (b192.down) (b193.down)) (J (b194.down) (b195.down))) (J (J (b196.down) (b197.down)) (J (b198.down) (b199.down)))) (J (J (J (b200.down) (b201.down)) (J (b202.down) (b203.down))) (J (J (b204.down) (b205.down)) (J (b206.down) (b207.down))))) (J (J (J (J (b208.down) (b209.down)) (J (b210.down) (b211.down))) (J (J (b212.down) (b213.down)) (J (b214.down) (b215.down)))) (J (J (J (b216.down) (b217.down)) (J (b218.down) (b219.down))) (J (J (b220.down) (b221.down)) (J (b222.down) (b223.down)))))) (J (J (J (J (J (b224.down) (b225.down)) (J (b226.down) (b227.down))) (J (J (b228.down) (b229.down)) (J (b230.down) (b231.down)))) (J (J (J (b232.down) (b233.down)) (J (b234.down) (b235.down))) (J (J (b236.down) (b237.down)) (J (b238.down) (b239.down))))) (J (J (J (J (b240.down) (b241.down)) (J (b242.down) (b243.down))) (J (J (b244.down) (b245.down)) (J (b246.down) (b247.down)))) (J (J (J (b248.down) (b249.down)) (J (b250.down) (b251.down))) (J (J (b252.down) (b253.down)) (J (b254.down) (b255.down)))))))))
  simpa only [Nat.zero_add] using hfull i

theorem class_accept (S : State) :
    (if S = Finset.univ then 1 else 0) = qaccept (classOf S) :=
  class_accept_of_checks classes_checked S

theorem class_transitions (S : State) :
    (strictNext S).val.map classOf = (qtargets (classOf S) : Multiset Q) :=
  class_transitions_of_checks classes_checked S

end A249967Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a249967.main := by
  exact A249967Formula.of_counts _
    (A249967Proof.a_eq_binomial_of_certificate
      A249967Proof.class_accept A249967Proof.class_transitions)
