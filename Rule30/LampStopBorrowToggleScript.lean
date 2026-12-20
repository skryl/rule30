import Rule30.LampStopBorrowToggleBoundary

/-!
A finite list of stationary commands on the same two exteriors for
every length, list and starting value. Monitoring the 28-site window
at every tick gives exactly the positive READ instructions, with no
extra matches after the program ends.
-/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace Closed
open HiddenTile.Restart (Past Bar)

open Probe (Op Script state compile)

def program (v : List Op) : Script := fun k => v[k]?.getD .hold
def load (v : List Op) (s : Bool) := seed (compile (program v)) s (3*v.length)

variable {x : Row} {s : Bool} {v : List Op} {k : Nat}

theorem setting (l : k<v.length) : program v k=v[k] := by
  rw [program,List.getElem?_eq_getElem l];rfl

theorem frontiers (v : List Op) (s : Bool) :
    Past (load v s) (-23-1152*↑v.length) ∧
    (∀i,0<i → load v s i=false) ∧
    ∀i,i< -23 → load v s i=load v (!s) i := by
  have d := exterior (compile (program v)) s (3*v.length)
  rwa [show -23-384*↑(3*v.length:Nat)=(-23:Int)-1152*↑v.length by omega] at d

theorem output (h : Fits x (load v s)) (l : k≤v.length) :
    run x (288*k) (-19)=state (program v) s k := by
  rw [show 288*k=96*(3*k) by omega,register h _ (by omega),Probe.computes]

theorem preserve (h : Fits x (load v s)) (l : k<v.length) (r : v[k]=.read) :
    run x (288*(k+1)) (-19)=run x (288*k) (-19) := by
  rw [output h (by omega),output h (by omega),state,setting l,r]
  cases state (program v) s k <;> rfl

theorem exact_time (h : Fits x (load v s)) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃k : Nat, ∃l : k<v.length,
        t=288*k+96 ∧ v[k]=.read ∧ state (program v) s k=true := by
  rw [probe h]
  constructor
  · rintro ⟨i,b,r,y,g⟩
    obtain ⟨k,rfl,q⟩ := (Probe.adjacent _ _).mp g
    have l : k<v.length := by omega
    rw [setting l] at q
    exact ⟨k,l,by omega,q,by rwa [←Probe.computes]⟩
  rintro ⟨k,l,r,q,a⟩
  rw [←setting l] at q
  exact ⟨3*k,by omega,by omega,by rwa [Probe.computes],(Probe.adjacent _ _).mpr ⟨k,rfl,q⟩⟩

theorem physical (h : Fits x (load v s)) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃k : Nat, ∃l : k<v.length,
        t=288*k+96 ∧ v[k]=.read ∧ run x (288*k) (-19)=true := by
  rw [exact_time h]
  apply exists_congr
  intro k
  apply exists_congr
  intro l
  rw [output h (by omega)]

theorem eventual (v : List Op) (s : Bool) :
    Probe.detector.eventually (load v s) ↔
      ∃k : Nat, ∃l : k<v.length, v[k]=.read ∧ state (program v) s k=true := by
  have a : Fits (load v s) (load v s) := fun _ _ => rfl
  constructor
  · rintro ⟨t,z⟩
    obtain ⟨k,l,_,e⟩ := (exact_time a t).mp z
    exact ⟨k,l,e⟩
  rintro ⟨k,l,e⟩
  exact ⟨_,(exact_time a _).mpr ⟨k,l,rfl,e⟩⟩

end Closed
end Rule30.LampStop.Borrow.Toggle
