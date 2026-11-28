import StepCells

/-! Exact step-infimum numerators for the signed profile
p=69/56, q=25/28, w=3/28 on a grid with D=476*t cells.
The common denominator is 26656*t. -/
namespace Erdos142BlockCertificate.SignedRational

def Lnum (_t i : ℕ) : ℤ := 69*(i:ℤ)
def Wnum (t i : ℕ) : ℤ := min (2856*(t:ℤ)+50*(i:ℤ)) (26656*(t:ℤ)-69*((i:ℤ)+1))
def Unum (t j : ℕ) : ℤ := 26656*(t:ℤ)-138*((j:ℤ)+1)
def Pnum (t j : ℕ) : ℤ := min (Unum t j) (2856*(t:ℤ)+100*(j:ℤ))
def Vnum (t j : ℕ) : ℤ := min (11900*(t:ℤ)+19*(j:ℤ)) (20944*(t:ℤ)-100*((j:ℤ)+1))
def Mnum (t j : ℕ) : ℤ := min (Vnum t j) (6188*(t:ℤ)+138*(j:ℤ))

theorem lower_numerators (t i : ℕ) (hi : i<238*t) :
    Lnum t i≤26656*(t:ℤ) ∧ Wnum t i≤26656*(t:ℤ) ∧
    0≤Lnum t i+Wnum t i ∧ Lnum t i+Wnum t i≤26656*(t:ℤ) := by
  have wh : Wnum t i≤26656*(t:ℤ)-69*((i:ℤ)+1) := min_le_right _ _
  have wl : -(Lnum t i)≤Wnum t i := by
    apply le_min <;> dsimp [Lnum] <;> omega
  dsimp [Lnum] at *
  omega

theorem upper_numerators (t j : ℕ) (hj : j<200*t) :
    Pnum t j≤26656*(t:ℤ) ∧ Unum t j≤26656*(t:ℤ) ∧
    Vnum t j≤26656*(t:ℤ) ∧ Mnum t j≤26656*(t:ℤ) ∧
    0≤Pnum t j+Vnum t j ∧ 0≤Mnum t j+Unum t j := by
  have uh : Unum t j≤26656*(t:ℤ) := by dsimp [Unum];omega
  have ph : Pnum t j≤26656*(t:ℤ) := (min_le_left _ _).trans uh
  have vh : Vnum t j≤26656*(t:ℤ) := (min_le_left _ _).trans (by omega)
  have mh : Mnum t j≤26656*(t:ℤ) := (min_le_left _ _).trans vh
  have v0 : 0≤Vnum t j := by apply le_min <;> omega
  have vu : -(Unum t j)≤Vnum t j := by
    apply le_min <;> dsimp [Unum] <;> omega
  have mu : -(Unum t j)≤Mnum t j := by
    apply le_min vu
    dsimp [Unum]
    omega
  have pv : -(Vnum t j)≤Pnum t j := le_min (by omega) (by omega)
  exact ⟨ph,uh,vh,mh,by omega,by omega⟩

theorem angular_numerators (t j : ℕ) :
    Pnum t j+Unum t j+2*Vnum t j≤53312*(t:ℤ) ∧
    Pnum t j+Unum t j+2*Mnum t j≤53312*(t:ℤ) := by
  have ph : Pnum t j≤2856*(t:ℤ)+100*(j:ℤ) := min_le_right _ _
  have vh : Vnum t j≤11900*(t:ℤ)+19*(j:ℤ) := min_le_left _ _
  have mh : Mnum t j≤Vnum t j := min_le_left _ _
  dsimp [Unum]
  omega

theorem ll_numerators (t i j k : ℕ) (h : i+j≤2*k+1) :
    Lnum t i+Lnum t j+Pnum t k≤26656*(t:ℤ) ∧
    Lnum t i+Lnum t j+Unum t k≤26656*(t:ℤ) ∧
    Wnum t i+Wnum t j+Vnum t k≤26656*(t:ℤ) ∧
    Wnum t i+Wnum t j+Mnum t k≤26656*(t:ℤ) := by
  have ph : Pnum t k≤Unum t k := min_le_left _ _
  have whi : Wnum t i≤2856*(t:ℤ)+50*(i:ℤ) := min_le_left _ _
  have whj : Wnum t j≤2856*(t:ℤ)+50*(j:ℤ) := min_le_left _ _
  have vh : Vnum t k≤20944*(t:ℤ)-100*((k:ℤ)+1) := min_le_right _ _
  have mh : Mnum t k≤Vnum t k := min_le_left _ _
  dsimp [Lnum,Unum] at *
  omega

theorem lh_numerators (t i j k : ℕ) (h : i+j+238*t≤2*k+1) :
    Pnum t j+2*Wnum t i+2*Vnum t k≤26656*(t:ℤ) ∧
    Pnum t j+2*Wnum t i+2*Mnum t k≤26656*(t:ℤ) ∧
    Mnum t j+2*Lnum t i+2*Unum t k≤26656*(t:ℤ) ∧
    Mnum t j+2*Lnum t i+2*Pnum t k≤26656*(t:ℤ) := by
  have phj : Pnum t j≤2856*(t:ℤ)+100*(j:ℤ) := min_le_right _ _
  have whi : Wnum t i≤2856*(t:ℤ)+50*(i:ℤ) := min_le_left _ _
  have vht : Vnum t k≤20944*(t:ℤ)-100*((k:ℤ)+1) := min_le_right _ _
  have mht : Mnum t k≤Vnum t k := min_le_left _ _
  have mhj : Mnum t j≤6188*(t:ℤ)+138*(j:ℤ) := min_le_right _ _
  have pht : Pnum t k≤Unum t k := min_le_left _ _
  dsimp [Lnum,Unum] at *
  omega

theorem Wnum_piecewise (t i : ℕ) :
    Wnum t i=if i<200*t then 2856*(t:ℤ)+50*(i:ℤ)
      else 26656*(t:ℤ)-69*((i:ℤ)+1) := by
  unfold Wnum
  split_ifs with h
  · apply min_eq_left;omega
  · apply min_eq_right;omega

theorem Pnum_piecewise (t j : ℕ) :
    Pnum t j=if j<100*t then 2856*(t:ℤ)+100*(j:ℤ)
      else Unum t j := by
  unfold Pnum
  split_ifs with h
  · apply min_eq_right;dsimp [Unum];omega
  · apply min_eq_left;dsimp [Unum];omega

theorem Vnum_piecewise (t j : ℕ) :
    Vnum t j=if j<76*t then 11900*(t:ℤ)+19*(j:ℤ)
      else 20944*(t:ℤ)-100*((j:ℤ)+1) := by
  unfold Vnum
  split_ifs with h
  · apply min_eq_left;omega
  · apply min_eq_right;omega

theorem Mnum_piecewise (t j : ℕ) :
    Mnum t j=if j<48*t then 6188*(t:ℤ)+138*(j:ℤ)
      else Vnum t j := by
  unfold Mnum
  split_ifs with h
  · apply min_eq_right
    apply le_min <;> omega
  · apply min_eq_left
    exact (min_le_left _ _).trans (by omega)

#print axioms lower_numerators
#print axioms upper_numerators
#print axioms ll_numerators
#print axioms lh_numerators
#print axioms Mnum_piecewise

end Erdos142BlockCertificate.SignedRational
