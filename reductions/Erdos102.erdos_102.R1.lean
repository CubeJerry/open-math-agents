import FormalConjectures.ErdosProblems.«102»

-- Credit: @PetrouilFan
-- Reduction of Erdős 102.  Upstream proves the API equivalence `tendsto_h_iff`
-- between the eventual lower bound on `h c n` and a finite-point rich-line density
-- statement.  H1 is that geometric density statement (the genuine open core); H2 is
-- the proved transfer bridge.  Together they are exactly the target.

namespace OMA.R_Erdos102_erdos_102_R1

open Erdos102
open EuclideanGeometry
open Filter

-- The genuinely open geometric density statement. The positive-density condition
-- is necessary: `oldH1_false` below refutes the unrestricted formulation.
def H1 : Prop := ∀ c : ℝ, 0 < c → ∀ M : ℕ, ∀ᶠ n in atTop,
    ∀ P : Finset ℝ², P.card = n → c * (n : ℝ) ^ 2 ≤ richLineCount P →
      ∃ L, IsLine L ∧ M ≤ pointsOn P L

-- The upstream-proved transfer lemma (tendsto_h_iff).
def H2 : Prop := ∀ c : ℝ,
    (∀ M : ℕ, ∀ᶠ n in atTop,
      ∀ P : Finset ℝ², P.card = n → c * (n : ℝ) ^ 2 ≤ richLineCount P →
        ∃ L, IsLine L ∧ M ≤ pointsOn P L) →
    ∀ M : ℕ, ∀ᶠ n in atTop, (M : ℕ∞) ≤ h c n

theorem main : H1 → H2 → type_of% @Erdos102.erdos_102 := by
  intro h1 h2 c hc M
  exact h2 c (h1 c hc) M

open scoped Classical in
private lemma line_count_le_two (P : Finset ℝ²) (hP : Cospherical (P : Set ℝ²))
    (L : AffineSubspace ℝ ℝ²) (hL : IsLine L) :
    (P.filter (· ∈ L)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have hai := (Finset.mem_filter.mp ha).1
  have hbi := (Finset.mem_filter.mp hb).1
  have hci := (Finset.mem_filter.mp hc).1
  have hn : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    affineIndependent_iff_not_collinear_set.mp
      (hP.affineIndependent_of_mem_of_ne hai hbi hci hab hac hbc)
  apply hn
  apply collinear_iff_finrank_le_one.mpr
  have hsub : ({a, b, c} : Set ℝ²) ⊆ (L : Set ℝ²) := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2,
      (Finset.mem_filter.mp hc).2⟩
  have hd : vectorSpan ℝ ({a, b, c} : Set ℝ²) ≤ L.direction := by
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.2 hsub)
  exact (Submodule.finrank_mono hd).trans (le_of_eq hL)

private lemma many_circle_points (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ Cospherical (P : Set ℝ²) := by
  classical
  let f (i : ℕ) : ℝ² := WithLp.toLp 2
    ![(1 - (i : ℝ)^2) / (1 + (i : ℝ)^2), 2 * (i : ℝ) / (1 + (i : ℝ)^2)]
  have hinj : Function.Injective f := by
    intro i j h
    have hi : (1 : ℝ) + (i : ℝ)^2 ≠ 0 := by positivity
    have hj : (1 : ℝ) + (j : ℝ)^2 ≠ 0 := by positivity
    have h0 := congrArg (fun p : ℝ² => p 0) h
    change (1 - (i : ℝ)^2) / (1 + (i : ℝ)^2) =
      (1 - (j : ℝ)^2) / (1 + (j : ℝ)^2) at h0
    field_simp at h0
    have hs : (i : ℝ)^2 = (j : ℝ)^2 := by nlinarith
    have he := (sq_eq_sq₀ (Nat.cast_nonneg i) (Nat.cast_nonneg j)).mp hs
    exact_mod_cast he
  have hnorm (i : ℕ) : ‖f i‖ = 1 := by
    have hd : (1 : ℝ) + (i : ℝ)^2 ≠ 0 := by positivity
    have hs : ‖f i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [f, Fin.sum_univ_two]
      field_simp
      ring
    nlinarith [norm_nonneg (f i)]
  have hcos : Cospherical (Set.range f) := by
    refine ⟨0, 1, ?_⟩
    rintro x ⟨i, rfl⟩
    simpa using hnorm i
  refine ⟨(Finset.range n).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · apply Cospherical.subset _ hcos
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Set.mem_range_self i

/-- The unrestricted density statement is false at `c = 0`: a finite subset
of a circle can have any prescribed size, and a line contains at most two of its points. -/
lemma oldH1_false :
    ¬ (∀ c : ℝ, ∀ M : ℕ, ∀ᶠ n in atTop,
      ∀ P : Finset ℝ², P.card = n → c * (n : ℝ) ^ 2 ≤ richLineCount P →
        ∃ L, IsLine L ∧ M ≤ pointsOn P L) := by
  classical
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h 0 3)
  obtain ⟨P, hP, hcircle⟩ := many_circle_points N
  obtain ⟨L, hL, hcount⟩ := hN N le_rfl P hP (by simp)
  have hbound := line_count_le_two P hcircle L hL
  change 3 ≤ (P.filter (· ∈ L)).card at hcount
  omega

end OMA.R_Erdos102_erdos_102_R1
