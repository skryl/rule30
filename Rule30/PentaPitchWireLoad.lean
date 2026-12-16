import Rule30.PentaPitchWireStock

/-! At each input contact the same back arm supplies its initial
bit or its delayed source sample. At site zero every high comes
from a live sample. Initial data cannot reach this site. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

variable {D N : Nat} (d : 3≤D) (h : 1≤N) (a mask : Bits) (x : Film)
include d h

theorem data (m : Nat) :
    loadedValue D N a mask x m=(Wire.value D N mask x m || preload D N a ↑(21*m)) := by
  have l := length d h
  rw [loadedValue,split d _ _ _ _ _ _ (by unfold contact;omega),
    show contact m+↑(39*m:Nat)=↑(21*m:Nat) by unfold contact;omega,
    (exact d h mask x _).back _ (by unfold contact;omega)]
  rfl

theorem slot (j : Nat) : loadedValue D N a mask x (D*j)=
    if j<N then a j else voltage mask x (j-N) := by
  rw [data d h,Wire.exact d h,linearly]
  have p : 0<D := by omega
  have f : 0<21*D := by omega
  have v : preload D N a ↑(21*(D*j))=if j<N then a j else false := by
    simp only [preload]
    rw [show (↑(21*(D*j):Nat):Int).toNat=21*(D*j) by omega,←Nat.mul_assoc,Nat.mul_div_cancel_left _ f]
    simp [Nat.mul_assoc]
  rw [v,Nat.mul_div_cancel_left _ p]
  have e : D∣D*j := ⟨_,rfl⟩
  by_cases b : j<N
  · simp [b,e,Nat.not_le_of_lt b]
  simp [b,e,Nat.le_of_not_gt b]

theorem off (m : Nat) (e : ¬D∣m) : loadedValue D N a mask x m=false := by
  rw [data d h,Wire.exact d h,linearly,if_neg (fun b => e b.1),Bool.false_or]
  cases y : preload D N a ↑(21*m)
  · rfl
  obtain ⟨j,_,_,q⟩ := (initialized d _ _ _).mp y
  exact False.elim (e ⟨j,by omega⟩)

theorem zero : site D N (↑(delay D N)-1)=0 := by
  rw [edge d h];rfl

theorem stationary (t : Nat) :
    watch D N a mask x t=true ↔ ∃k,t=9+21*D*k ∧ voltage mask x k=true := by
  have w := length d h
  rw [watch,split d _ _ _ _ _ _ (by omega),below d _ _ _ (by omega),Bool.or_false,
    (exact d h mask x _).back _ (by omega),transported d h]
  unfold delay at w
  constructor
  · rintro ⟨k,b,_,f⟩
    rw [target,Nat.mul_add] at f
    exact ⟨k,by rw [Nat.mul_assoc];unfold delay at f;omega,b⟩
  rintro ⟨k,f,b⟩
  rw [Nat.mul_assoc] at f
  have y := Nat.mul_le_mul_right k d
  refine ⟨k,b,by unfold send;omega,?_⟩
  rw [target,Nat.mul_add];unfold delay;omega

end Rule30.Penta.Pitch.Wire.Train
