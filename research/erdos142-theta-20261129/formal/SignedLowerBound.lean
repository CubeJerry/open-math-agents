import SignedCells
import RothBridge

/-!
The rational signed profile with parameters p=69/56, q=25/28, w=3/28
has a compact, fully symbolic finite-grid certificate of density 30409/100000.
This module transfers that certificate to the exact extremal function used
in Erdős problem 142. It proves a lower bound; it does not prove an asymptotic
formula or a matching upper bound.
-/

namespace Erdos142SignedLowerBound
noncomputable section

open Real Erdos142BlockCertificate

theorem roth_eventual_of_constant (C : ℝ)
    (hC : 2*sqrt (log (100000/30409))<C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      (N:ℝ)*exp (-C*sqrt (log (N:ℝ)))≤(rothNumberNat N:ℝ) := by
  apply Erdos142BlockCertificate.roth_eventual_of_constant (30409/100000)
    339864000000000000000003 476000000000000000
    SignedRational.LargeMesh.density_30409 (by norm_num) (by norm_num) C
  norm_num at hC ⊢
  exact hC

theorem r_three_eventual_of_constant (C : ℝ)
    (hC : 2*sqrt (log (100000/30409))<C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      (N:ℝ)*exp (-C*sqrt (log (N:ℝ)))≤
        (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) := by
  obtain ⟨N₀,hN₀⟩ := roth_eventual_of_constant C hC
  refine ⟨N₀,?_⟩
  intro N hN
  exact (hN₀ N hN).trans (by
    exact_mod_cast Erdos142Bridge.rothNumberNat_le_maxCard_three N)

theorem r_three_eventual_epsilon (ε : ℝ) (hε : 0<ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      (N:ℝ)*exp (-(2*sqrt (log (100000/30409))+ε)*sqrt (log (N:ℝ)))≤
        (Set.IsAPOfLengthFree.maxCard 3 N:ℝ) :=
  r_three_eventual_of_constant _ (by linarith)

theorem leading_constant_lt_three_tenths :
    2*sqrt (log (100000/30409))<2*sqrt (log (10/3)) := by
  have h := log_lt_log (by norm_num : (0:ℝ)<100000/30409)
    (by norm_num : (100000/30409:ℝ)<10/3)
  have ha := log_nonneg (by norm_num : (1:ℝ)≤100000/30409)
  have hs := sqrt_lt_sqrt ha h
  linarith

#print axioms r_three_eventual_of_constant
#print axioms r_three_eventual_epsilon
#print axioms leading_constant_lt_three_tenths

end
end Erdos142SignedLowerBound
