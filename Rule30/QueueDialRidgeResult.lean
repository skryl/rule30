import Rule30.QueueDialRidgePath

/-! Both queue operations now stay inside the passive station chain
and use adjacent moves. One temporary bit per crossed station carries
the phase. The observation is still external and the comparator field
and active station count still have unbounded extent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line

variable (p : CTS.Program)

def report (x : Row) (n u : Nat) :=
  ∃d t,(run x d 0 && !Kite.last x d)=true ∧
    path p (Orbit.localRow x d) d n t ∧ u=d+6*t ∧
    Orbit.relay x d u 0=some (false,true)

def halts (x : Row) := ∃n u,report p x n u

variable (w : Word)

theorem equivalent (n u : Nat) :
    report p (Orbit.code.row w) n u ↔ Ripple.report p (Orbit.code.row w) n u := by
  simp only [report,Ripple.report,Kite.triggered,Orbit.starts]
  constructor
  · rintro ⟨d,t,rfl,h,l,g⟩
    rw [Orbit.centered] at h
    exact ⟨_,t,rfl,by rw [Orbit.centered,←route];exact h,l,g⟩
  rintro ⟨d,t,rfl,h,l,g⟩
  rw [Orbit.centered] at h
  exact ⟨_,t,rfl,by rw [Orbit.centered,route];exact h,l,g⟩

theorem exact (n u : Nat) :
    report p (Orbit.code.row w) n u ↔
    (∀i<n,flow p w i≠[]) ∧ flow p w n=[] ∧ u=body w+6*(2^(3*n)*2) :=
  (equivalent ..).trans (Ripple.exact p w n u)

theorem unique {n u m v : Nat} (g : report p (Orbit.code.row w) n u)
    (h : report p (Orbit.code.row w) m v) : n=m ∧ u=v :=
  Ripple.unique p w ((equivalent ..).mp g) ((equivalent ..).mp h)

theorem agrees : halts p (Orbit.code.row w) ↔ Ripple.halts p (Orbit.code.row w) :=
  exists_congr fun n => exists_congr fun u => equivalent p w n u

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (Orbit.code.row (Penta.CM.input a s)) ↔ Two.CM.Terminates a s :=
  (agrees ..).trans (Ripple.fixed a s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
