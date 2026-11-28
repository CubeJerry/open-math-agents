import OMAStatements.S_oeis_a115362
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed

/-!
The indicator of the powers of four has a geometric Dirichlet series.
Its Dirichlet convolution with the constant sequence one is precisely
the divisor-sum sequence in the canonical statement. Multiplication of
absolutely convergent Dirichlet series then gives the conjectured formula.

We credit Paul Barry's sequence, Ruskey and Deugau's generalized ruler
description, Ralf Stephan's 2015 conjecture, and the existing statement
by leandrohcggo-maker. This is an elementary completion of the exact
base-four identity, using standard geometric-series and convolution
theorems, not a claim to a new general method. Related prime-adic
Dirichlet-series identities were already known.
-/

namespace A115362Proof

lemma ratio_two (s : ℂ) : (4 : ℂ) ^ (-s) = (2 : ℂ) ^ (-2 * s) := by
  calc
    (4 : ℂ) ^ (-s) = ((2 : ℂ) ^ (2 : ℕ)) ^ (-s) := by norm_num
    _ = (2 : ℂ) ^ ((2 : ℂ) * (-s)) :=
      (Complex.natCast_cpow_natCast_mul 2 2 (-s)).symm
    _ = (2 : ℂ) ^ (-2 * s) := by congr 1; ring

lemma ratio_norm (s : ℂ) (hs : 1 < s.re) : ‖(4 : ℂ) ^ (-s)‖ < 1 := by
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  simp only [Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma power_term (s : ℂ) (k : ℕ) :
    (((4 ^ k : ℕ) : ℂ) ^ s)⁻¹ = ((4 : ℂ) ^ (-s)) ^ k := by
  rw [← Complex.cpow_neg]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  calc
    ((4 : ℂ) ^ k) ^ (-s) = (4 : ℂ) ^ ((k : ℂ) * (-s)) :=
      (Complex.natCast_cpow_natCast_mul 4 k (-s)).symm
    _ = ((4 : ℂ) ^ (-s)) ^ k := by rw [mul_comm, Complex.cpow_mul_nat]

end A115362Proof

namespace A115362Proof
open OMA.S_oeis_a115362

theorem powerOfFour_term (s : ℂ) (k : ℕ) :
    LSeries.term powerOfFour s (4^k) = ((4:ℂ)^(-s))^k := by
  classical
  rw [LSeries.term_of_ne_zero (pow_ne_zero k (by decide : (4:ℕ) ≠ 0))]
  have hk : 4^k ∈ Set.range (fun j : ℕ => 4^j) := ⟨k,rfl⟩
  simp only [powerOfFour, if_pos hk, one_div]
  exact power_term s k

theorem powerOfFour_series (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum powerOfFour s (1 / (1 - (4:ℂ)^(-s))) := by
  classical
  have hinj : Function.Injective (fun k : ℕ => 4^k) :=
    Nat.pow_right_injective (by decide)
  change HasSum (LSeries.term powerOfFour s) _
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    simp [LSeries.term, powerOfFour, hn]
  · simpa only [Function.comp_def, powerOfFour_term, one_div] using
      hasSum_geometric_of_norm_lt_one (ratio_norm s hs)

end A115362Proof

namespace A115362Proof

open OMA.S_oeis_a115362

lemma coefficients_eq_convolution :
    coefficients = LSeries.convolution powerOfFour 1 := by
  rw [LSeries.convolution_def]
  funext n
  simp only [coefficients, Pi.one_apply, mul_one]
  exact (Nat.sum_divisorsAntidiagonal (fun d _ => powerOfFour d)).symm

lemma solution_of_power (s : ℂ) (hs : 1 < s.re)
    (hp : LSeriesHasSum powerOfFour s ((1 - (2 : ℂ) ^ (-2 * s))⁻¹)) :
    LSeriesHasSum coefficients s (riemannZeta s / (1 - (2 : ℂ) ^ (-2 * s))) := by
  rw [coefficients_eq_convolution]
  simpa only [div_eq_mul_inv, mul_comm] using hp.convolution (LSeriesHasSum_one hs)

end A115362Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a115362.main := by
  intro s hs
  apply A115362Proof.solution_of_power s hs
  simpa only [A115362Proof.ratio_two, one_div] using
    A115362Proof.powerOfFour_series s hs
