import Rule30.CouplerStripeSelectGateWire

/-! All four pairs of live values work on the same receiver. They also occur as the two actual outputs of a preceding ordinary block. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def pins (y : Row) (i : Int) (f : Table) (m : Nat) (c p : Bool) : Row := fun k =>
  if k<0 then false else
  let j := port i m
  if k<j then build y i f m k else
  if k=j then c else if k=j+1 then true else if k=j+2 ∨ k=j+3 then p else false

theorem commonTape (y : Row) (i : Int) (f : Table) (m : Nat) (c p d q : Bool)
    (k : Int) (l : k≠port i m) (a : k≠port i m+2) (b : k≠port i m+3) :
    pins y i f m c p k=pins y i f m d q k := by
  simp [pins,l,a,b]

theorem independent (y : Row) (i : Int) (f : Table) (m : Nat) (c p : Bool) (l : 0≤i) :
    Dock (right (pins y i f m c p) (delay m+4)) y i (f c p) := by
  have w : 0≤port i m := by unfold port;omega
  have h : Dock (pins y i f m c p) (build y i f m) (port i m) c := by
    refine ⟨?_,?_,?_⟩
    · intro k u v
      simp [pins,v,show ¬k<0 by omega]
    · simp [pins,show ¬port i m<0 by omega]
    unfold pins
    dsimp only
    repeat' first | rfl | omega | split
  apply operate h l
  all_goals
    unfold pins
    dsimp only
    repeat' first | rfl | omega | split

theorem actual (f : Table) (c p : Bool) (ys : List Op) :
    let r := mode p (!c) true
    let x := seed (.combine 0 0 r f::ys) false
    let j := port (size ys) 0
    right x 64 j=c ∧ right x 64 (j+2)=p ∧
    Has (right x 132) ys (f c p) := by
  have h := wire [] ys 0 0 (mode p (!c) true) f false
  rw [List.nil_append,elapsed,follow] at h
  dsimp only
  have a := h.1.command.1
  have b := h.1.memory.1
  have e : emit (mode p (!c) true) false=c := by cases c <;> rfl
  have d : left (mode p (!c) true) false=p := by cases p <;> rfl
  rw [e] at a
  rw [d] at b
  have u := h.2
  rw [a,b] at u
  exact ⟨a,b,u⟩

end Rule30.WriteChain.Select.Gate
