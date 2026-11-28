import OMAStatements.S_oeis_a192031


namespace A192031Proof
open PowerSeries OMA.S_oeis_a192031
noncomputable def den : PowerSeries ℚ := (1-X)^3 * (1+X)^2 * (1+X^2)^3
noncomputable def num : PowerSeries ℚ :=
  X^3 * (9 + 3*X^2 + 9*X^3 - 22*X^4 + 3*X^5 - 10*X^6 - 11*X^7 +
    16*X^8 + 2*X^9 + 6*X^10 + 3*X^11 - 3*X^12 - 3*X^13)
end A192031Proof



namespace A192031Proof
open PowerSeries OMA.S_oeis_a192031

theorem a_tail (m : ℕ) : a (m+6) = row (4 + (m/4 : ℕ)) (m%4) := by
  simp only [a, if_neg (by omega : ¬m+6<3), if_neg (by omega : ¬m+6<6),
    Nat.add_sub_cancel]

theorem four_step (m : ℕ) :
    a (m+18) - 3*a (m+14) + 3*a (m+10) - a (m+6) = 0 := by
  have e18 : m+18 = (m+12)+6 := by omega
  have e14 : m+14 = (m+8)+6 := by omega
  have e10 : m+10 = (m+4)+6 := by omega
  rw [e18, e14, e10, a_tail, a_tail, a_tail, a_tail]
  have q12 : (m+12)/4 = m/4+3 := by omega
  have q8 : (m+8)/4 = m/4+2 := by omega
  have q4 : (m+4)/4 = m/4+1 := by omega
  have r12 : (m+12)%4 = m%4 := by omega
  have r8 : (m+8)%4 = m%4 := by omega
  have r4 : (m+4)%4 = m%4 := by omega
  rw [q12, q8, q4, r12, r8, r4]
  have hm : m%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hr : m%4 <;> simp only [row] <;> push_cast <;> ring

set_option maxHeartbeats 1000000 in
theorem wide_gf : mk a * (1-X^4)^3 = (1+X)*num := by
  let g : PowerSeries ℚ := mk a
  have hl : g * (1-X^4)^3 =
      g*X^0 - 3 • (g*X^4) + 3 • (g*X^8) - g*X^12 := by
    simp only [nsmul_eq_mul]
    ring
  have hr : (1+X)*num =
      9 • (X : PowerSeries ℚ)^3 + 9 • X^4 + 3 • X^5 + 12 • X^6
      - 13 • X^7 - 19 • X^8 - 7 • X^9 - 21 • X^10 + 5 • X^11
      + 18 • X^12 + 8 • X^13 + 9 • X^14 - 6 • X^16 - 3 • X^17 := by
    simp only [num, nsmul_eq_mul]
    ring
  change g * (1-X^4)^3 = _
  rw [hl, hr]
  ext n
  simp only [map_add, map_sub, map_nsmul]
  by_cases hn : n < 18
  · interval_cases n <;>
      norm_num [g, a, row, coeff_mul_X_pow', coeff_X_pow, nsmul_eq_mul]
  · have hc (k : ℕ) (hk : k ≤ n) : coeff n (g*X^k) = a (n-k) := by
      rw [coeff_mul_X_pow', if_pos hk]
      simp only [g, coeff_mk]
    have hx (k : ℕ) (hk : k < n) : coeff n (X^k : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (by omega)]
    simp (disch := omega) only [hc, hx, nsmul_eq_mul, mul_zero, add_zero,
      sub_zero, Nat.sub_zero]
    have h := four_step (n-18)
    have e18 : n-18+18 = n := by omega
    have e14 : n-18+14 = n-4 := by omega
    have e10 : n-18+10 = n-8 := by omega
    have e6 : n-18+6 = n-12 := by omega
    rw [e18, e14, e10, e6] at h
    exact h

theorem gf : mk a * den = num := by
  have hd : den * (1+X) = (1-X^4)^3 := by
    simp only [den]
    ring
  have hw : (mk a * den) * (1+X) = num * (1+X) := by
    rw [mul_assoc, hd, wide_gf, mul_comm num]
  have hn : (1+X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num at hc
  exact mul_right_cancel₀ hn hw

end A192031Proof


namespace A192031Proof
open PowerSeries OMA.S_oeis_a192031

set_option maxHeartbeats 1000000 in
theorem recurrence_of_gf (hgf : mk a * den = num) (n : ℕ) (hn : 16 < n) :
    a n = a (n-1) - a (n-2) + a (n-3) + 2*a (n-4) - 2*a (n-5) +
      2*a (n-6) - 2*a (n-7) - a (n-8) + a (n-9) - a (n-10) + a (n-11) := by
  let g : PowerSeries ℚ := mk a
  have hl : g * den =
      g * X^0 - g * X^1 + g * X^2 - g * X^3 - 2 • (g * X^4) +
      2 • (g * X^5) - 2 • (g * X^6) + 2 • (g * X^7) + g * X^8 -
      g * X^9 + g * X^10 - g * X^11 := by
    simp only [den, nsmul_eq_mul]
    ring
  have hr : num =
      9 • (X : PowerSeries ℚ)^3 + 3 • X^5 + 9 • X^6 - 22 • X^7 +
      3 • X^8 - 10 • X^9 - 11 • X^10 + 16 • X^11 + 2 • X^12 +
      6 • X^13 + 3 • X^14 - 3 • X^15 - 3 • X^16 := by
    simp only [num, nsmul_eq_mul]
    ring
  have hc (k : ℕ) (hk : k ≤ n) : coeff n (g * X^k) = a (n-k) := by
    rw [coeff_mul_X_pow', if_pos hk]
    simp only [g, coeff_mk]
  have hx (k : ℕ) (hk : k < n) : coeff n (X^k : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  change g * den = num at hgf
  rw [hl, hr] at hgf
  have h := congrArg (coeff n) hgf
  simp only [map_add, map_sub, map_nsmul] at h
  simp (disch := omega) only [hc, hx, nsmul_eq_mul, mul_zero, add_zero,
    sub_zero, Nat.sub_zero] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

end A192031Proof


namespace A192031Proof
open PowerSeries OMA.S_oeis_a192031

theorem target :
    mk a * ((1-X)^3 * (1+X)^2 * (1+X^2)^3) =
      X^3 * (9 + 3*X^2 + 9*X^3 - 22*X^4 + 3*X^5 - 10*X^6 - 11*X^7 +
        16*X^8 + 2*X^9 + 6*X^10 + 3*X^11 - 3*X^12 - 3*X^13) ∧
    ∀ n : ℕ, 16 < n →
      a n = a (n-1) - a (n-2) + a (n-3) + 2*a (n-4) - 2*a (n-5) +
        2*a (n-6) - 2*a (n-7) - a (n-8) + a (n-9) - a (n-10) + a (n-11) := by
  exact ⟨gf, recurrence_of_gf gf⟩

end A192031Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a192031.main :=
  A192031Proof.target
