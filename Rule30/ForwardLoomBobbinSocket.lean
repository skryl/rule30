import Rule30.ForwardLoomBobbinRelay
import Rule30.FlareBobbinSingleResult

namespace Rule30.ForwardLoom.Bobbin.Machine

open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Bobbin (Socket)
open Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
open HiddenTile.Ivy.Fifo (Word)

/-- Only initial socket data and physical packet / shield conditions
at the first grown entrance enter the hypotheses. -/
structure SocketWire (p : CTS.Program) (e : Encoding) (n : Nat) (w : Word) : Prop where
  ready : Socket (e.row w) (site n)
  send : Halts CTS.next CTS.halted (CTS.initial p w) → retry (run (e.row w) 29) (n+1)
  idle : ¬Halts CTS.next CTS.halted (CTS.initial p w) → protectedRun (run (e.row w) 29) (n+1)

variable {p : CTS.Program} {e : Encoding} {n : Nat} {w : Word}

theorem SocketWire.alarm (a : SocketWire p e n w) :
    Halts CTS.next CTS.halted (CTS.initial p w) ↔ rings (e.row w) := by
  constructor
  · intro h
    obtain ⟨i,q⟩ := retry_rings (a.send h)
    exact ⟨29+i,by rw [run_add];exact q⟩
  rintro ⟨i,h⟩
  by_cases l : i≤29
  · exact False.elim (a.ready.quiet l h)
  apply Classical.byContradiction
  intro g
  exact protected_quiet (a.idle g) ⟨i-29,by
    rw [←run_add,Nat.add_sub_of_le (by omega)];exact h⟩

theorem SocketWire.result (a : SocketWire p e n w) :
    (Halts CTS.next CTS.halted (CTS.initial p w) ↔ Column.detects (e.row w)) ∧
    (Halts CTS.next CTS.halted (CTS.initial p w) ↔ Prefix.alarm.eventually (e.row w)) ∧
    (¬Halts CTS.next CTS.halted (CTS.initial p w) ↔ Column.Heartbeat.intact (e.row w)) := by
  have b := a.ready.rest.ready.armed
  rw [a.alarm,Column.equivalence b,Prefix.hears,Column.Heartbeat.exact_clock b]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

set_option maxRecDepth 7500 in
/-- Realize the post-extension hypotheses on the same generic FIFO
encoder, for X0 and Y0, using the last two copies of the train. -/
theorem record (n : Nat) (b : Bool) :
    SocketWire source (Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.code n)
      n (Fifo.load [b]) := by
  refine ⟨?_,?_,?_⟩
  · rw [Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.placed]
    exact Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.socket ..
  · intro h
    have e := (outcomes b).mp h
    subst b
    rw [Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.placed]
    refine ⟨0,0,0,1106,1262,.start (highRest n false),
      (Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single.track n (i:=0) (by decide)).2.1,by decide,by decide,?_,?_,by decide⟩
    · exact (Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single.packets n (t:=1106) (by decide)).mpr (by omega)
    exact (Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single.packets n (t:=1262) (by decide)).mpr (by omega)
  intro h
  have e : b=true := by
    cases b
    · exact False.elim (h ((outcomes false).mpr rfl))
    rfl
  subst b
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.placed]
  exact .inr ⟨0,0,0,.start (highRest n true),by intros;omega,Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single.shield n⟩

end Rule30.ForwardLoom.Bobbin.Machine
