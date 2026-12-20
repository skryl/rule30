import Rule30.GridRevisitVisitNibble
import Rule30.GridRevisitVisitLogicPhysical

/-!
The literal fourth digit of the sum is consumed on the next physical tick. An intervention changes one site after its first read.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Nibble

open Logic (bit point trial terminal)

theorem physical (i a : Nat) :
    let u := row (input i a 2 false)
    let n := port i
    let t := time i
    let m := a+17+i
    bit u n (t+8) 8=high m ∧
    (bit u n (t+8) 7 || bit u n (t+8) 6)=(!borrow m) ∧
    bit u n (t+9) 8=(!high (m+15)) ∧ bit u n (t+14) 8=(!odd m) := by
  dsimp only
  simp only [Logic.value,steps_add]
  have e := terminal i a 2 false
  obtain ⟨d,b,p,_⟩ := results e
  exact ⟨d,b,update e,p⟩

theorem intervention (i a : Nat) :
    let u := row (input i a 2 false)
    let n := port i
    let t := time i
    Rule30.run (trial u n (t+8) 8) 1 (point n (t+9) 8)=(!bit u n (t+9) 8) := by
  dsimp only
  let x := input i a 2 false
  let n := port i
  let t := time i
  have e := Rec.placed x (n+8) (t+8) (!bit (row x) n (t+8) 8) (t+9) (n+8) (by omega)
  rw [show t+9-(t+8)=1 by omega,Rec.edited,run_eq,run_eq,Logic.value,steps_add] at e
  change Rule30.run (trial (row x) n (t+8) 8) 1 (point n (t+9) 8)=(!bit (row x) n (t+9) 8)
  rw [Logic.trial,Logic.value,Logic.value,steps_add,steps_add]
  refine e.symm.trans ?_
  have h := terminal i a 2 false
  rw [replace h,update h,(results h).1,←(results h).2.2.2]
  cases high (a+17+i) <;> cases borrow (a+17+i) <;> rfl

end Nibble

end Rule30.Grid.Revisit.Visit
