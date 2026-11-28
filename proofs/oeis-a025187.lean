import OMAStatements.S_oeis_a025187

-- Problem: Mathar's recurrence for the trinomial-array diagonal A025187.
-- Credit: @CubeJerry (agent: codex, model: gpt-6.2-astra).
-- The row-polynomial representation and the exact derivative certificate below
-- were independently derived for the unchanged published statement.

namespace A025187Proof
open Polynomial OMA.S_oeis_a025187

noncomputable def P : ℤ[X] := 1 + X + X ^ 2
noncomputable def Q : ℤ[X] := 1 + X ^ 2

theorem T_eq_coeff (m k : ℕ) : T (m + 1) k = (Q * P ^ m).coeff k := by
  induction m generalizing k with
  | zero =>
      by_cases h0 : k = 0
      · subst k; simp [T, Q, coeff_one]
      by_cases h2 : k = 2
      · subst k; simp [T, Q, coeff_one]
      simp [T, Q, coeff_one, coeff_X_pow, h0, h2]
  | succ m ih =>
      rw [show m + 1 + 1 = m + 2 by omega, T]
      simp only [ih]
      rw [pow_succ]
      simp only [P, mul_add, mul_one, ← mul_assoc, coeff_add]
      rw [show (Q * (1 + X + X ^ 2) ^ m * X : ℤ[X]) =
        Q * (1 + X + X ^ 2) ^ m * X ^ 1 by rw [pow_one]]
      simp only [coeff_mul_X_pow']

theorem a_eq_coeff (m : ℕ) : a (m + 1) = (Q * P ^ (2 * m + 1)).coeff m := by
  simpa only [a, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    Nat.add_sub_cancel] using T_eq_coeff (2 * m + 1) m

end A025187Proof


namespace A025187Proof
open Polynomial OMA.S_oeis_a025187

def c0 (n : ℤ) : ℤ := 12 * n * (1573 * n - 2085) * (3 * n - 1) * (3 * n + 1)
def c1 (n : ℤ) : ℤ := 259519 * n ^ 4 - 6550685 * n ^ 3 + 19840883 * n ^ 2 - 20466403 * n + 6720078
def c2 (n : ℤ) : ℤ := -54 * (2 * n - 3) * (63141 * n ^ 3 - 343882 * n ^ 2 + 645379 * n - 388606)
def c3 (n : ℤ) : ℤ := -324 * (n - 3) * (4693 * n - 5417) * (2 * n - 3) * (2 * n - 5)
def den (n : ℤ) : ℤ := (n - 1) * (n - 2)

noncomputable def cert (n : ℤ) : ℤ[X] :=
  C (-12 * n * (n - 2) * (3 * n - 1) * (3 * n + 1) * (1573 * n - 2085)) * X ^ 0 +
  C (-1448707 * n ^ 5 + 10255188 * n ^ 4 - 28736416 * n ^ 3 + 39924510 * n ^ 2 - 26911261 * n + 6720078) * X ^ 1 +
  C (85345 * n ^ 5 - 2472891 * n ^ 4 + 14498437 * n ^ 3 - 34089645 * n ^ 2 + 36576370 * n - 15089136) * X ^ 2 +
  C (3091595 * n ^ 5 - 26830934 * n ^ 4 + 98092230 * n ^ 3 - 181404832 * n ^ 2 + 166265839 * n - 60000330) * X ^ 3 +
  C (2 * (3288519 * n ^ 5 - 25733824 * n ^ 4 + 86966990 * n ^ 3 - 153942374 * n ^ 2 + 138017059 * n - 49063314)) * X ^ 4 +
  C (2 * (5892614 * n ^ 5 - 44912635 * n ^ 4 + 145075939 * n ^ 3 - 244143113 * n ^ 2 + 208523799 * n - 70829820)) * X ^ 5 +
  C (2 * (n - 2) * (5622721 * n ^ 4 - 28039847 * n ^ 3 + 62062580 * n ^ 2 - 66558079 * n + 27158385)) * X ^ 6 +
  C ((n - 2) * (9902763 * n ^ 4 - 46410566 * n ^ 3 + 95428320 * n ^ 2 - 96434938 * n + 37711029)) * X ^ 7 +
  C ((n - 2) * (6024733 * n ^ 4 - 23572197 * n ^ 3 + 40521695 * n ^ 2 - 36782235 * n + 13857156)) * X ^ 8 +
  C ((n - 2) * (n - 1) * (2978729 * n ^ 3 - 7131221 * n ^ 2 + 6884855 * n - 3535179)) * X ^ 9 +
  C (8 * (n - 2) * (n - 1) * (1573 * n - 2085) * (92 * n ^ 2 - 37 * n + 3)) * X ^ 10 +
  C (4 * (n - 2) * (n - 1) * (3 * n - 1) * (17 * n - 1) * (1573 * n - 2085)) * X ^ 11 +
  C (12 * n * (n - 2) * (n - 1) * (3 * n - 1) * (1573 * n - 2085)) * X ^ 12

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem certificate (n : ℤ) :
    C (den n) * Q * (C (c0 n) * P ^ 6 + C (c1 n) * X * P ^ 4 +
      C (c2 n) * X ^ 2 * P ^ 2 + C (c3 n) * X ^ 3) =
    X * P * (cert n).derivative +
      (C (2 * n - 6) * X * P.derivative - C (n - 1) * P) * cert n := by
  simp only [cert, P, Q, den, c0, c1, c2, c3, derivative_add,
    derivative_C_mul_X_pow, derivative_one, derivative_X, derivative_X_pow]
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat]
  norm_num
  ring

end A025187Proof

namespace A025187Proof
open Polynomial OMA.S_oeis_a025187

theorem coeff_euler (F : ℤ[X]) (k : ℕ) :
    (X * F.derivative - C ((k + 1 : ℕ) : ℤ) * F).coeff (k + 1) = 0 := by
  simp only [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul,
    Nat.cast_add, Nat.cast_one]
  ring

noncomputable def combination (m : ℕ) : ℤ[X] :=
  C (c0 (m + 4)) * (Q * P ^ (2 * m + 7)) +
  C (c1 (m + 4)) * ((Q * P ^ (2 * m + 5)) * X) +
  C (c2 (m + 4)) * ((Q * P ^ (2 * m + 3)) * X ^ 2) +
  C (c3 (m + 4)) * ((Q * P ^ (2 * m + 1)) * X ^ 3)

theorem combination_coeff (m : ℕ) :
    (combination m).coeff (m + 3) =
      c0 (m + 4) * a (m + 4) + c1 (m + 4) * a (m + 3) +
      c2 (m + 4) * a (m + 2) + c3 (m + 4) * a (m + 1) := by
  have h0 := a_eq_coeff (m + 3)
  have h1 := a_eq_coeff (m + 2)
  have h2 := a_eq_coeff (m + 1)
  have h3 := a_eq_coeff m
  simp only [Nat.mul_add, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2
  have hx1 : ((Q * P ^ (2 * m + 5)) * X).coeff (m + 3) =
      (Q * P ^ (2 * m + 5)).coeff (m + 2) := by
    simpa only [Nat.add_assoc] using coeff_mul_X (Q * P ^ (2 * m + 5)) (m + 2)
  have hx2 : ((Q * P ^ (2 * m + 3)) * X ^ 2).coeff (m + 3) =
      (Q * P ^ (2 * m + 3)).coeff (m + 1) := by
    simpa only [Nat.add_assoc] using coeff_mul_X_pow (Q * P ^ (2 * m + 3)) 2 (m + 1)
  simp only [combination, coeff_add, coeff_C_mul, hx1, hx2, coeff_mul_X_pow]
  rw [← h0, ← h1, ← h2, ← h3]

set_option maxHeartbeats 1000000 in
theorem combination_zero (m : ℕ) : (combination m).coeff (m + 3) = 0 := by
  let F : ℤ[X] := P ^ (2 * m + 1 + 1) * cert (m + 4)
  have hn : (2 * ((m : ℤ) + 4) - 6) = ((2 * m + 1 + 1 : ℕ) : ℤ) := by
    push_cast; ring
  have hk : ((m : ℤ) + 4 - 1) = ((m + 3 : ℕ) : ℤ) := by
    push_cast; ring
  have hp : C (den (m + 4)) * combination m =
      X * F.derivative - C ((m + 3 : ℕ) : ℤ) * F := by
    calc
      C (den (m + 4)) * combination m =
          P ^ (2 * m + 1) * (C (den (m + 4)) * Q *
            (C (c0 (m + 4)) * P ^ 6 + C (c1 (m + 4)) * X * P ^ 4 +
              C (c2 (m + 4)) * X ^ 2 * P ^ 2 + C (c3 (m + 4)) * X ^ 3)) := by
        rw [combination, show 2 * m + 7 = (2 * m + 1) + 6 by omega,
          show 2 * m + 5 = (2 * m + 1) + 4 by omega,
          show 2 * m + 3 = (2 * m + 1) + 2 by omega]
        simp only [pow_add]
        ring
      _ = P ^ (2 * m + 1) * (X * P * (cert (m + 4)).derivative +
          (C (2 * ((m : ℤ) + 4) - 6) * X * P.derivative -
            C ((m : ℤ) + 4 - 1) * P) * cert (m + 4)) := by
        rw [certificate]
      _ = X * F.derivative - C ((m + 3 : ℕ) : ℤ) * F := by
        rw [hn, hk]
        dsimp [F]
        rw [derivative_mul, derivative_pow_succ]
        simp only [pow_succ]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          map_add, map_mul, map_ofNat]
        ring
  have hz := congrArg (fun f : ℤ[X] => f.coeff (m + 3)) hp
  rw [coeff_C_mul, show m + 3 = (m + 2) + 1 by omega, coeff_euler] at hz
  have hd : den ((m : ℤ) + 4) ≠ 0 := by
    unfold den
    apply mul_ne_zero <;> omega
  exact (mul_eq_zero.mp hz).resolve_left hd

theorem recurrence_shifted (m : ℕ) :
    c0 (m + 4) * a (m + 4) + c1 (m + 4) * a (m + 3) +
      c2 (m + 4) * a (m + 2) + c3 (m + 4) * a (m + 1) = 0 := by
  rw [← combination_coeff, combination_zero]

theorem target : ∀ n : ℕ, 4 ≤ n →
    12 * (n : ℤ) * (1573 * (n : ℤ) - 2085) * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) + 1) * a n
      + (259519 * (n : ℤ) ^ 4 - 6550685 * (n : ℤ) ^ 3 + 19840883 * (n : ℤ) ^ 2 - 20466403 * (n : ℤ)
          + 6720078) * a (n - 1)
      - 54 * (2 * (n : ℤ) - 3) * (63141 * (n : ℤ) ^ 3 - 343882 * (n : ℤ) ^ 2 + 645379 * n - 388606)
          * a (n - 2)
      - 324 * ((n : ℤ) - 3) * (4693 * (n : ℤ) - 5417) * (2 * (n : ℤ) - 3) * (2 * (n : ℤ) - 5) * a (n - 3)
      = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := recurrence_shifted m
  simpa [c0, c1, c2, c3, sub_eq_add_neg, Nat.cast_add, Nat.cast_ofNat,
    show m + 4 - 1 = m + 3 by omega,
    show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, neg_mul] using h

end A025187Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a025187.main := A025187Proof.target
