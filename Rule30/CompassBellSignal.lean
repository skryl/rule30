import Rule30.CompassBellOutput
import Rule30.CookQueue

/-!
A precise distinction between the state at a marked operation
and a detector unrestricted in time. With this encoding, a copy
of the positive gate inputs occurs in every thirteen strobes.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open HeadPilot (live)

theorem visible (p : Target) (w : Word) (i : Nat) :
    let c := iterateSource next (initial p.prog w) i
    let t := clock (radius p w) (input p w) i
    ∃ W, Beam.Width (run (input p w) (t+1)) W ∧
      decode W=(p,c.phase.val,c.tape) ∧
      (run (input p w) (t+1) (↑t+10)=true ↔ p.marked c) := by
  dsimp only
  let a := launch p (program p) 0 w
  let t := clock (radius p w) (input p w) i
  have h : Beam.Width (run (input p w) (t+1)) (64*a+2*(t+1)) := by
    rw [input,install,encoded]
    exact Beam.width a _
  exact ⟨_,h,onPulse p w i h,signal p w i⟩

theorem copy (s : Nat) (h : s%13=3) : gate (live s)=true := by
  rw [gate,show 1=0+1 from rfl,HeadPilot.tick,Ruler.origin]
  change localRule (live s (↑(9:Nat))) (live s (↑(10:Nat))) (live s (↑(11:Nat)))=true
  rw [atRay s 9 (by decide),atRay s 10 (by decide),atRay s 11 (by decide),h]
  decide +kernel

theorem often (p : Target) (w : Word) (n : Nat) :
    ∃ u, n≤u ∧ u<n+13 ∧ atTime (input p w) (32*u)=true := by
  let a := launch p (program p) 0 w
  let u := n+(3+12*(a+n))%13
  refine ⟨u,Nat.le_add_right ..,by unfold u;omega,?_⟩
  rw [←physical,input,install,encoded,row,HeadPilot.advance]
  apply copy
  change (a+u)%13=3
  unfold u;omega

theorem unmarked (p : Target) : ¬Halts next p.marked (initial p.prog []) := by
  rintro ⟨m,e⟩
  exact Queue.silent (p:=p) (c:=initial p.prog []) rfl m e

theorem allWords (m : Cook.Marker) (p r : Target) (u v : Word) :
    m.eventually (input p u) ↔ m.eventually (input r v) := by
  rw [input,input,install,install,encoded,encoded,row,row,live,live]
  exact m.phases Cook.pilotReturns (Nat.zero_le _) (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Bell
