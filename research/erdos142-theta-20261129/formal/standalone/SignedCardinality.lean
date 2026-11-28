import SignedMembership
import LargeSigmaCard
namespace Erdos142BlockCertificate.SignedRational.LargeMesh
noncomputable section

theorem cellIndex_card : Fintype.card CellIndex=999998*15433752556000 := by
  have h : Nat.card CellIndex=999998*columnCount 1000 :=
    natCard_signed_rectangles 1000 999998
  have hn : Nat.card CellIndex=999998*15433752556000 :=
    h.trans (congrArg (fun c : ℕ => 999998*c) columnCount_1000)
  exact Nat.card_eq_fintype_card.symm.trans hn


#print axioms cellIndex_card
end
end Erdos142BlockCertificate.SignedRational.LargeMesh
