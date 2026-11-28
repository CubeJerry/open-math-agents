import OMAStatements.S_oeis_a329012
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-!
The index n=5^(L+2) has at least L consecutive decimal sixes.
The coefficient gcd at a power-of-five index is six. The quotient
(10^n-4^n)/6 then has the desired digits because the subtracted term
is smaller than every place in that block. A residue calculation
modulo sixty turns the strict error bound into exact decimal digits.

The sequence and conjecture are due to Clark Kimberling, and the
underlying polynomial program to Peter J. C. Moses. We use the exact
already-written statement by krezojh, including its content definition.
-/

namespace A329012Proof

open OMA.S_oeis_a329012

private theorem five_pow_mod_six (k : ℕ) :
    5 ^ k % 6 = if k % 2 = 0 then 1 else 5 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : k % 2 = 0
    · have hk' : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk']
    · have hk' : (k + 1) % 2 = 0 := by omega
      simp [hk, hk']

private theorem six_dvd_factor (k : ℕ) :
    6 ∣ (if k % 2 = 0 then 5 ^ k - 1 else 5 ^ k + 1) := by
  apply Nat.dvd_of_mod_eq_zero
  have h := five_pow_mod_six k
  have hp : 0 < 5 ^ k := pow_pos (by decide) _
  split_ifs with hk
  · rw [if_pos hk] at h
    omega
  · rw [if_neg hk] at h
    omega

private theorem six_dvd_content (n : ℕ) : 6 ∣ content n := by
  apply Finset.dvd_gcd
  intro k hk
  exact dvd_mul_of_dvd_right (six_dvd_factor k) _

private theorem content_dvd_first (n : ℕ) (hn : 0 < n) :
    content n ∣ n * 5 ^ (n - 1) * 6 := by
  have h := Finset.gcd_dvd (f := coeff n)
    (show 1 ∈ Finset.range (n + 1) by simp; omega)
  change content n ∣ coeff n 1 at h
  simpa [coeff] using h

private theorem content_coprime_five (n : ℕ) (hn : 0 < n) :
    Nat.Coprime (content n) 5 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
  intro h
  have hd := Finset.gcd_dvd (f := coeff n)
    (show n ∈ Finset.range (n + 1) by simp)
  change content n ∣ coeff n n at hd
  have hh : 5 ∣ coeff n n := dvd_trans h hd
  simp only [coeff, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, one_mul] at hh
  have hp : 0 < 5 ^ n := pow_pos (by decide) _
  have hmod : 5 ^ n % 5 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ]
  split_ifs at hh <;>
    have hzero := Nat.mod_eq_zero_of_dvd hh <;> omega

theorem content_pow_five (k : ℕ) : content (5 ^ k) = 6 := by
  apply Nat.dvd_antisymm
  · have hn : 0 < 5 ^ k := pow_pos (by decide) _
    have hc := content_coprime_five (5 ^ k) hn
    have hcop := (hc.pow_right k).mul_right (hc.pow_right (5 ^ k - 1))
    exact hcop.dvd_mul_left.mp (content_dvd_first (5 ^ k) hn)
  · exact six_dvd_content _

end A329012Proof

namespace A329012Proof

theorem growth (L : ℕ) : 4 * (L + 2) ≤ 5 ^ (L + 2) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [show L + 1 + 2 = (L + 2) + 1 by omega, pow_succ]
    omega

theorem error_lt_of_growth (n L : ℕ) (hn : 4 * (L + 2) ≤ n) :
    4 ^ n < 10 ^ (n - L - 2) := by
  have hpow : 10 ^ (L + 2) ≤ 2 ^ n := by
    calc
      10 ^ (L + 2) ≤ (2 ^ 4) ^ (L + 2) :=
        Nat.pow_le_pow_left (by decide : 10 ≤ 2 ^ 4) _
      _ = 2 ^ (4 * (L + 2)) := by rw [pow_mul]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hsub : L + 2 ≤ n := by omega
  have hlt : 4 ^ n * 10 ^ (L + 2) <
      10 ^ (n - (L + 2)) * 10 ^ (L + 2) := by
    calc
      4 ^ n * 10 ^ (L + 2) ≤ 4 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hpow
      _ = 8 ^ n := by rw [← mul_pow]; norm_num
      _ < 10 ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 10 ^ (n - (L + 2)) * 10 ^ (L + 2) := by
        rw [← pow_add, Nat.sub_add_cancel hsub]
  have h := Nat.lt_of_mul_lt_mul_right hlt
  simpa only [Nat.sub_sub] using h

theorem error_lt (L : ℕ) :
    4 ^ (5 ^ (L + 2)) < 10 ^ (5 ^ (L + 2) - L - 2) :=
  error_lt_of_growth _ _ (growth L)

end A329012Proof

namespace A329012Proof

theorem pow_ten_mod_sixty (k : ℕ) : 10 ^ (k + 2) % 60 = 40 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ, Nat.mul_mod, ih]

theorem digit_six (n p : ℕ) (hp : p + 2 ≤ n) (herr : 4 ^ n < 10 ^ p) :
    10 ^ p ≤ (10 ^ n - 4 ^ n) / 6 ∧
      (((10 ^ n - 4 ^ n) / 6) / 10 ^ p) % 10 = 6 := by
  have he : 2 ≤ n - p := by omega
  have hm : 10 ^ (n - p) % 60 = 40 := by
    simpa [Nat.sub_add_cancel he] using pow_ten_mod_sixty (n - p - 2)
  let q := 10 ^ (n - p) / 60
  have hM : 10 ^ (n - p) = 60 * q + 40 := by
    have h := Nat.mod_add_div (10 ^ (n - p)) 60
    dsimp [q]
    omega
  have hT : 0 < 10 ^ p := by positivity
  have hfac : 10 ^ n = 10 ^ (n - p) * 10 ^ p := by
    rw [← pow_add, Nat.sub_add_cancel (show p ≤ n by omega)]
  have hpow : 4 ^ n ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) _
  have heq : (10 ^ n - 4 ^ n) + 4 ^ n = (60 * q + 40) * 10 ^ p := by
    calc
      _ = 10 ^ n := Nat.sub_add_cancel hpow
      _ = _ := by rw [hfac, hM]
  have hlo : (10 * q + 6) * (6 * 10 ^ p) ≤ 10 ^ n - 4 ^ n := by
    nlinarith
  have hhi : 10 ^ n - 4 ^ n < (10 * q + 6 + 1) * (6 * 10 ^ p) := by
    calc
      _ ≤ 10 ^ n := Nat.sub_le _ _
      _ = (60 * q + 40) * 10 ^ p := by rw [hfac, hM]
      _ < _ := by nlinarith
  have hd : (10 ^ n - 4 ^ n) / (6 * 10 ^ p) = 10 * q + 6 :=
    Nat.div_eq_of_lt_le hlo hhi
  have hv : (10 ^ n - 4 ^ n) / 6 / 10 ^ p = 10 * q + 6 := by
    simpa [Nat.div_div_eq_div_mul] using hd
  constructor
  · have hb := Nat.div_mul_le_self ((10 ^ n - 4 ^ n) / 6) (10 ^ p)
    rw [hv] at hb
    nlinarith
  · rw [hv]
    omega

end A329012Proof

open OMA.S_oeis_a329012

namespace A329012Proof

theorem repeated_sixes (L : ℕ) (hL : 0 < L) :
    HasRepeatedDigits (a (5 ^ (L + 2))) L := by
  let n := 5 ^ (L + 2)
  have hn : 4 * (L + 2) ≤ n := growth L
  have herr : 4 ^ n < 10 ^ (n - L - 2) := error_lt L
  have ha : a (5 ^ (L + 2)) = (10 ^ n - 4 ^ n) / 6 := by
    simp only [a, content_pow_five, n]
  rw [ha]
  let j := n - L - 1
  have hj : j + L - 1 = n - 2 := by dsimp [j]; omega
  refine ⟨j, 6, by decide, ?_, ?_⟩
  · rw [hj]
    exact (digit_six n (n - 2) (by omega)
      (lt_of_lt_of_le herr (Nat.pow_le_pow_right (by decide) (by omega)))).1
  · intro i hi
    exact (digit_six n (j + i) (by dsimp [j]; omega)
      (lt_of_lt_of_le herr
        (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)))).2

end A329012Proof

theorem OMA.solution : ∀ L : ℕ, 0 < L →
    ∃ n : ℕ, 0 < n ∧ HasRepeatedDigits (a n) L := by
  intro L hL
  exact ⟨5 ^ (L + 2), by positivity, A329012Proof.repeated_sixes L hL⟩
