import Rule30.PentaPitchWireRun

/-! A linear stream indexed by the sending block. No output bit
can appear at any other block contact. -/
namespace Rule30.Penta.Pitch.Wire
set_option Elab.async false

def linearly (D N : Nat) (a : Bits) : Bits := fun m =>
  if D∣m ∧ N≤m/D then a (m/D-N) else false

def arm (D N : Nat) (mask : Bits) (x : Film) : Film := fun t i =>
  wire D N mask x t (i+1)

variable {D N : Nat} (d : 3≤D) (h : 1≤N) (mask : Bits) (x : Film)
include d h

theorem clear (m : Nat) (e : ¬∃k,m=D*(k+N)) : value D N mask x m=false := by
  cases b : value D N mask x m
  · rfl
  obtain ⟨k,_,w⟩ := (sole d h mask x m).mp b
  exact False.elim (e ⟨k,w⟩)

theorem exact : value D N mask x=linearly D N (voltage mask x) := by
  funext m
  rw [linearly]
  split
  · rename_i a
    have f : m=D*(m/D-N+N) := by
      rw [Nat.sub_add_cancel a.2,Nat.mul_div_cancel' a.1]
    exact (congrArg (value D N mask x) f).trans (reaches d h _ _ _)
  rename_i a
  apply clear d h
  rintro ⟨k,rfl⟩
  apply a
  exact ⟨⟨_,rfl⟩,by rw [Nat.mul_div_cancel_left _ (by omega)];omega⟩

theorem onSite (m : Nat) :
    site D N (pin m+1)=pin m ∧
    arm D N mask x (39*m) (pin m)=linearly D N (voltage mask x) m := by
  rw [arm,show pin m+1=contact m by unfold pin contact;omega]
  exact ⟨atContact d h _,congrFun (exact d h mask x) m⟩

theorem copies (k : Nat) :
    arm D N mask x (39*(D*(k+N))) (pin (D*(k+N)))=
      (mask k && x (39*k+8) (-1-18*↑k)) := by
  rw [arm,show pin (D*(k+N))+1=contact (D*(k+N)) by unfold pin contact;omega,
    show (-1-18*↑k:Int)=pin k by unfold pin;omega]
  exact reaches d h mask x k

theorem raw (r : Row) (k : Nat) :
    arm D N mask (run r) (39*(D*(k+N))) (pin (D*(k+N)))=
      (mask k && run r (39*k+8) (-1-18*↑k)) := copies d h mask _ _

end Rule30.Penta.Pitch.Wire
