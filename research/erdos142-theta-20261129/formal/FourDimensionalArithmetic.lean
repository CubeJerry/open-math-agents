import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Arithmetic certificate for the supplied four-dimensional volume benchmark.
The rational vertices and scalar inputs are data: this module does not prove
polygon membership, disjointness, measure formulas, geometric feasibility,
or a progression-free construction. It checks their signed shoelace sum,
the stated gain/volume identities, and the strict numerical comparison.
-/

namespace Erdos142FourDimensionalArithmetic
noncomputable section

abbrev Point := ℚ × ℚ

def determinant (p q : Point) : ℚ := p.1*q.2-q.1*p.2

def signedShoelace (vertices : List Point) : ℚ :=
  (List.zipWith determinant vertices (vertices.tail ++ vertices.take 1)).sum/2

def intersectionPieces : List (List Point) := [
  [(4416781/80000000, 4416781/80000000), (25/128, 4416781/80000000), (25/128, 3/16), (4416781/80000000, 273624657/1280000000)],
  [(4416781/80000000, -366375343/1280000000), (67197/400000, -122951/400000), (25/128, -122951/400000), (25/128, -122951/80000000), (4416781/80000000, -122951/80000000)],
  [(-39/128, 4416781/80000000), (-122951/80000000, 4416781/80000000), (-122951/80000000, 287243853/1280000000), (-23/128, 33/128), (-39/128, 21/128)],
  [(-39/128, -7/32), (-122951/80000000, -352756147/1280000000), (-122951/80000000, -122951/80000000), (-39/128, -122951/80000000)],
  [(25/128, 21/128), (110819/400000, 180291/800000), (110819/400000, 850959/3200000), (261271/1200000, 110819/400000), (25/128, 110819/400000)],
  [(25/128, -122951/400000), (93357/400000, -122951/400000), (110819/400000, -219709/800000), (110819/400000, -749041/3200000), (25/128, -7/32)]]

def jointFiberArea : ℚ := 120829218185171/600000000000000
def baseArea : ℝ := 206427919027/678822400000
def rectangleSide : ℝ := 1/400
def meanCapacity : ℝ := 35725133/80000000
def volumeGain : ℝ := 7535919664481/614400000000000000000
def idealVolume : ℝ := 159796842771583448480231907809/1727999440281600000000000000000
def target : ℝ := 1849501/20000000
def productOptimum : ℝ := (17-6*Real.sqrt 2)/28

theorem shoelace_sum : (intersectionPieces.map signedShoelace).sum=jointFiberArea := by
  norm_num [intersectionPieces,signedShoelace,determinant,jointFiberArea]

theorem gain_identity :
    rectangleSide^2*((jointFiberArea:ℝ)-meanCapacity^2)=volumeGain := by
  norm_num [rectangleSide,jointFiberArea,meanCapacity,volumeGain]

theorem gain_positive : 0<volumeGain := by norm_num [volumeGain]

theorem volume_identity : baseArea^2+volumeGain=idealVolume := by
  norm_num [baseArea,volumeGain,idealVolume]

theorem ideal_volume_gt_target : target < idealVolume := by
  norm_num [target,idealVolume]

theorem sqrt_two_lower : (21213203/15000000:ℝ)<Real.sqrt 2 := by
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs := Real.sqrt_nonneg (2:ℝ)
  have hq : (21213203/15000000:ℝ)^2<2 := by norm_num
  nlinarith only [hsq,hs,hq]

theorem target_gt_product_optimum_squared : productOptimum^2<target := by
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hq := sqrt_two_lower
  unfold productOptimum target
  nlinarith only [hsq,hq]

theorem ideal_volume_gt_product_optimum_squared : productOptimum^2 < idealVolume :=
  target_gt_product_optimum_squared.trans ideal_volume_gt_target

#print axioms shoelace_sum
#print axioms gain_identity
#print axioms gain_positive
#print axioms volume_identity
#print axioms ideal_volume_gt_target
#print axioms target_gt_product_optimum_squared
#print axioms ideal_volume_gt_product_optimum_squared

end
end Erdos142FourDimensionalArithmetic
