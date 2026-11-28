import SignedCardinality
namespace Erdos142BlockCertificate.SignedRational.LargeMesh
noncomputable section

theorem density_30409 : UniformDensity (30409/100000)
    339864000000000000000003 476000000000000000 := by
  apply uniformDensity_of_cells cells (by decide) (by decide)
    1000000 (by decide) (30409/100000) (potentialCoeff:ℝ) 339864000000000000000003
  · rw [cellIndex_card]
    norm_num
  · exact potentialCoeff_ge_two
  · exact potentialCoeff_pays
  · norm_num [potentialCoeff]

#print axioms cells
#print axioms cellIndex_card
#print axioms density_30409

end
end Erdos142BlockCertificate.SignedRational.LargeMesh
