import Rule30.ForwardLoomBeaconSignal

/-! Three independent vetoes. The writer head and literal table
bit both control the eventual generated value, and all later
ordinary updates retain the consequences of a single flip. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (lay)
open Watched.Control.Seven.Edge.Sound.Port (West)
open HiddenTile.Fir (view view_run)

def edit (x : Row) (n t : Nat) (i : Int) :=
  flip (run x (epoch n+t)) (site n+i)

variable {x : Row} {n : Nat} {v : Bool}

theorem Entry.writer (a : Entry x n (some v)) :
    run x (epoch n) (site n+44)=v := by
  have h := a.window.firstBit
  rw [snapshot,view,show site n+7+37=site n+44 by omega] at h
  exact h

theorem Entry.raw (a : Entry x n (some v)) :
    run x (epoch n+1) (site n+49)=true := by
  have h := a.window.raw
  rw [snapshot,view_run,←run_add,view,show site n+7+42=site n+49 by omega] at h
  exact h

theorem Entry.child (a : Entry x n (some v)) :
    answer x n v (site n+37+↑(age (some v)))=v := by
  have h := a.window.lastBit
  rw [snapshot,view_run,←run_add,view,show
    site n+7+(30+↑(age (some v)))=site n+37+↑(age (some v)) by omega] at h
  exact h

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem Preset.writerOff (a : Preset x n true) :
    let z := run (edit x n 0 44) 98
    z (site n+135)=false ∧ Quiet z := by
  have h := (reversed a.reached (site n+44)).move 98
  rw [head] at h
  refine ⟨?_,block (n:=n) (hold (u:=32) (t:=7)
    (z:=0xddc121b9f8be23ef2d2809c465102df017ee7)
    (by decide +kernel) (h.trim (by omega)))⟩
  dsimp only [edit,Nat.add_zero]
  rw [←h _ (by omega),show site n+135=site n+1+↑(134:Nat) by omega,Canal.upper]
  decide

theorem Preset.ruleOff (a : Preset x n true) :
    let z := run (edit x n 1 49) 97
    z (site n+135)=false ∧ Quiet z := by
  have h := (reversed (a.reached.move 1) (site n+49)).move 97
  rw [ruleBit,←run_add x] at h
  refine ⟨?_,block (n:=n) (hold (u:=32) (t:=7)
    (z:=0xe61a902fef916675c68aa8b7d8a4f83017ee7)
    (by decide +kernel) (h.trim (by omega)))⟩
  dsimp only [edit]
  rw [←h _ (by omega),show site n+135=site n+1+↑(134:Nat) by omega,Canal.upper]
  decide

theorem Preset.writerOn (a : Preset x n false) :
    let z := run (edit x n 0 44) 6
    z (site n+43)=true ∧ Sent z n 109 := by
  have h := (reversed a.reached (site n+44)).move 6
  rw [stophead] at h
  have q := output (t:=6) (z:=0xdd24de7b18f19c) (u:=109)
    (by decide +kernel) (b:=site n) (h.trim (by omega))
  refine ⟨?_,advance q.1 q.2⟩
  dsimp only [edit,Nat.add_zero]
  rw [←h _ (by omega),show site n+43=site n+1+↑(42:Nat) by omega,Canal.upper]
  decide

theorem Preset.childOff (a : Preset x n true) : Quiet (post x n true) := by
  rw [post,show age (some true)=98 from rfl,
    show site n+37+↑(98:Nat)=site n+135 by omega]
  exact a.inlet.suppress

theorem Preset.childOn (a : Preset x n false) : Sent (post x n false) n 109 := by
  rw [post,show age (some false)=6 from rfl,
    show site n+37+↑(6:Nat)=site n+43 by omega]
  exact a.inlet.raise

end Rule30.ForwardLoom.Beacon
