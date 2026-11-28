import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Arithmetic-only certificate for the supplied 17-bin amplification data.
The J values, mean capacities, and base area are numerical inputs. This module
does not prove their geometric interpretation, the pairing argument, or a
higher-dimensional progression-free construction or Roth lower bound.
-/

namespace Erdos142AmplifiedArithmetic
noncomputable section

structure Bin where
  lower : ℚ
  upper : ℚ
  q : ℚ
  J : ℚ
  mean : ℚ

def bins : List Bin := [
  ⟨0, 1/4000, 22625827/50000000, 4914509269533972571/24000000000000000000, 356774033/800000000⟩,
  ⟨1/4000, 1/2000, 22612809/50000000, 9817711356108453589/48000000000000000000, 356880099/800000000⟩,
  ⟨1/2000, 3/4000, 225997913/500000000, 3268803641048840787/16000000000000000000, 71397233/160000000⟩,
  ⟨3/4000, 1/1000, 56466947/125000000, 9795121510688062973/48000000000000000000, 357092231/800000000⟩,
  ⟨1/1000, 1/800, 225737617/500000000, 1956766915035234989/9600000000000000000, 357198297/800000000⟩,
  ⟨1/800, 3/2000, 28200931/62500000, 3257518129887366839/16000000000000000000, 357304363/800000000⟩,
  ⟨3/2000, 7/4000, 90190913/200000000, 9761280954145839689/48000000000000000000, 357410429/800000000⟩,
  ⟨7/4000, 1/500, 450694239/1000000000, 9750014268627392461/48000000000000000000, 71503299/160000000⟩,
  ⟨1/500, 9/4000, 225216959/500000000, 3246251444368919611/16000000000000000000, 357622561/800000000⟩,
  ⟨9/4000, 1/400, 112543401/250000000, 1945500229516787761/9600000000000000000, 357728627/800000000⟩,
  ⟨1/400, 11/4000, 89982659/200000000, 9716254712058932377/48000000000000000000, 357834693/800000000⟩,
  ⟨11/4000, 3/1000, 449652991/1000000000, 3235005008843913183/16000000000000000000, 357940759/800000000⟩,
  ⟨3/1000, 13/4000, 224696347/500000000, 9693782091002360321/48000000000000000000, 14321873/32000000⟩,
  ⟨13/4000, 7/2000, 224566201/500000000, 9682555905470794693/48000000000000000000, 358152891/800000000⟩,
  ⟨7/2000, 3/800, 89774423/200000000, 644755764662469511/3200000000000000000, 358258957/800000000⟩,
  ⟨3/800, 1/250, 448611753/1000000000, 9660120257918833877/48000000000000000000, 358365023/800000000⟩,
  ⟨1/250, 17/4000, 224175577/500000000, 9648900388919631049/48000000000000000000, 358471089/800000000⟩]

def gain : ℚ := 231590243/16000000000000
def baseArea : ℝ := 206427919027/678822400000
def effectiveBase : ℝ := 258047180709107019/848528000000000000
def cleanTarget : ℝ := 6082231/20000000
def rhoStar : ℝ := (17-6*Real.sqrt 2)/28

theorem selected_count : bins.length=17 := rfl

theorem bin_bounds : ∀ b ∈ bins, 0<b.q ∧ b.q^2<b.J := by
  norm_num [bins]

theorem bin_bounds_real : ∀ b ∈ bins,
    (0:ℝ)<(b.q:ℝ) ∧ (b.q:ℝ)^2<(b.J:ℝ) := by
  intro b hb
  obtain ⟨hq,hJ⟩ := bin_bounds b hb
  constructor
  · exact_mod_cast hq
  · exact_mod_cast hJ

theorem bin_widths : ∀ b ∈ bins, b.upper-b.lower=1/4000 := by
  norm_num [bins]

theorem total_gain_identity :
    (bins.map (fun b => (b.upper-b.lower)*(b.q-b.mean))).sum=gain := by
  norm_num [bins,gain]

theorem gain_positive : 0<gain := by norm_num [gain]

theorem effective_base_identity : baseArea+(gain:ℝ)=effectiveBase := by
  norm_num [baseArea,gain,effectiveBase]

theorem target_lt_effective_base : cleanTarget < effectiveBase := by
  norm_num [cleanTarget,effectiveBase]

theorem sqrt_two_lower : (14141461/10000000:ℝ)<Real.sqrt 2 := by
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs := Real.sqrt_nonneg (2:ℝ)
  have hq : (14141461/10000000:ℝ)^2<2 := by norm_num
  nlinarith only [hsq,hs,hq]

theorem rhoStar_lt_target : rhoStar < cleanTarget := by
  have h := sqrt_two_lower
  unfold rhoStar cleanTarget
  linarith only [h]

theorem rhoStar_lt_effective_base : rhoStar < effectiveBase :=
  rhoStar_lt_target.trans target_lt_effective_base

#print axioms selected_count
#print axioms bin_bounds
#print axioms bin_bounds_real
#print axioms bin_widths
#print axioms total_gain_identity
#print axioms gain_positive
#print axioms effective_base_identity
#print axioms target_lt_effective_base
#print axioms rhoStar_lt_target
#print axioms rhoStar_lt_effective_base

end
end Erdos142AmplifiedArithmetic
