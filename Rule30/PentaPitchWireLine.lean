import Rule30.PentaPitchWireTransfer

/-! The fixed-width register implementation gives exactly the
same physical pin values as the unfolded shift line. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

theorem slots (D N : Nat) {n m : Int} (a : n<↑(delay D N)) (b : m<↑(delay D N))
    (s : site D N n=site D N m)
    (q : decide (↑(delay D N)<2*n)=decide (↑(delay D N)<2*m)) : n=m := by
  rw [site,site,if_pos a,if_pos b] at s
  by_cases c : ↑(delay D N)<2*n <;> by_cases v : ↑(delay D N)<2*m
  · omega
  · simp [c,v] at q
  · simp [c,v] at q
  omega

theorem blank (D N t : Nat) (mask : Bits) (x : Film) (n : Int)
    (e : ↑(delay D N)≤n) : (state D N mask x t).back n=false := by
  cases t with
  | zero => rfl
  | succ t =>
    simp [state,step,show ¬n+1<↑(delay D N) by omega,show n+1≠↑(delay D N) by omega]

theorem startOf (j : Nat) : crossing j 0=pin (j+1)+1 := by unfold crossing;omega

theorem onePerSite (i : Int) (a : i≤ -1) :
    (∃j,i=pin j) ∨ (∃j k,k<17 ∧ i=crossing j k) := by
  let j := (-1-i).toNat/18
  by_cases z : i=pin j
  · exact Or.inl ⟨j,z⟩
  refine Or.inr ⟨j,(i-pin (j+1)-1).toNat,?_,?_⟩ <;>
    unfold crossing pin j at * <;> omega

theorem distinct {j k i m : Nat} (u : i<17) (v : m<17) :
    pin j≠crossing k i ∧ (crossing j i=crossing k m ↔ j=k ∧ i=m) := by
  unfold crossing pin;omega

variable {D N : Nat} (d : 3≤D) (h : 1≤N) (mask : Bits) (x : Film)
include d h

theorem edge : site D N (↑(delay D N)-1)=pin 0+1 := by
  have a := length d h
  unfold site pin;split <;> omega

theorem equals : value D N mask x=Wire.value D N mask x := by
  funext m
  have l := length d h
  exact (exact d h mask x _).back _ (by unfold contact;omega)

theorem all : value D N mask x=linearly D N (voltage mask x) := by
  rw [equals d h,Wire.exact d h]

theorem copies (k : Nat) :
    value D N mask x (D*(k+N))=(mask k && x (39*k+8) (-1-18*↑k)) := by
  rw [equals d h,Wire.reaches d h,voltage,send,
    show (-1-18*↑k:Int)=pin k by unfold pin;omega]

theorem sole (m : Nat) :
    value D N mask x m=true ↔ ∃k,voltage mask x k=true ∧ m=D*(k+N) := by
  rw [equals d h,Wire.sole d h]

end Rule30.Penta.Pitch.Wire.Train
