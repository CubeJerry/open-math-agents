import OMAStatements.S_oeis_a282031

import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
Proof of Thomas Baruchel's A282031 identity.
Canonical statement: @krezojh, pending PR42798.
Proof: @CubeJerry with Codex / GPT-6.2-Astra assistance.
The three divisor formulas are the independently stated OEIS formulas;
we prove their weighted summands cancel by the six residue classes modulo6.
Sources: https://oeis.org/A282031, https://oeis.org/A122858,
https://oeis.org/A229616. Michael Somos's divisor-sum formulas and
Peter Bala's A282031 divisor identity are credited as prior ingredients.
-/

namespace A282031Proof
open OMA.S_oeis_a282031
open scoped BigOperators

theorem weight_identity (d : ℕ) :
    2 * (-1 : ℤ) ^ d + weight229616 d +
      (if d % 3 = 0 then (-2 : ℤ) else 1) = 0 := by
  rw [neg_one_pow_eq_pow_mod_two]
  have h2 : d % 2 = (d % 6) % 2 := by omega
  have h3 : d % 3 = (d % 6) % 3 := by omega
  have h6 : d % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : d % 6 <;> norm_num [weight229616, h, h2, h3]

theorem identity (n : ℕ) :
    -3 * A122858 n - A229616 n + 4 * A282031 n = 0 := by
  by_cases hn : n = 0
  · subst n
    norm_num [A122858, A229616, A282031]
  · have hs : ∑ d ∈ n.divisors,
        (2 * (-1 : ℤ) ^ d + weight229616 d +
          (if d % 3 = 0 then (-2 : ℤ) else 1)) * (d : ℤ) = 0 := by
      simp only [weight_identity, zero_mul, Finset.sum_const_zero]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hs
    simp only [A122858, A229616, A282031, if_neg hn]
    linear_combination 12 * hs

end A282031Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a282031.main := A282031Proof.identity
