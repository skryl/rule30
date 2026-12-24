import Rule30.QueueDialRipplePath

/-! The exact same selected reports with no retained reflector.
The observer is still external. Even its passive filtering network
uses an unbounded number of finite-history stations, and temporary
echo distances grow without bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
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
    report p (Orbit.code.row w) n u ↔ Orbit.report p (Orbit.code.row w) n u := by
  simp only [report,Orbit.report,Kite.triggered,Orbit.starts]
  constructor
  · rintro ⟨d,t,rfl,h,l,g⟩
    rw [Orbit.centered,route] at h
    obtain ⟨a,y⟩ := h
    exact ⟨_,t,a,rfl,by rw [Orbit.centered];exact y,l,g⟩
  rintro ⟨d,t,a,rfl,h,l,g⟩
  rw [Orbit.centered] at h
  exact ⟨_,t,rfl,by rw [Orbit.centered,route];exact ⟨a,h⟩,l,g⟩

theorem exact (n u : Nat) :
    report p (Orbit.code.row w) n u ↔
    (∀i<n,flow p w i≠[]) ∧ flow p w n=[] ∧ u=body w+6*(2^(3*n)*2) :=
  (equivalent ..).trans (Orbit.exact p w n u)

theorem unique {n u m v : Nat} (g : report p (Orbit.code.row w) n u)
    (h : report p (Orbit.code.row w) m v) : n=m ∧ u=v :=
  Orbit.unique p w ((equivalent ..).mp g) ((equivalent ..).mp h)

theorem agrees : halts p (Orbit.code.row w) ↔ Orbit.halts p (Orbit.code.row w) :=
  exists_congr fun n => exists_congr fun u => equivalent p w n u

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (Orbit.code.row (Penta.CM.input a s)) ↔ Two.CM.Terminates a s :=
  (agrees ..).trans (Orbit.fixed a s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
