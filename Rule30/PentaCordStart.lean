import Rule30.PentaCordSeed

namespace Rule30.Penta.Cord
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove)
open Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}

def launch (P A : Tape) : Board × Bool :=
  let x := seed P A
  finish (Rail.finish P A.length x) (Rail.collect P x A.length)

theorem initial (P A : Tape) :
    Contains (launch P A).1 (Penta.turn P ⟨0,A⟩) ∧
    ((launch P A).2=true ↔ (Penta.turn P ⟨0,A⟩).ones=[]) := by
  have h : Live (seed P A) (Rail.commands P (A.map some) ++ []) profile 0 := by
    rw [List.append_nil];exact mounted P A
  have k := Rail.control h
  have e := Rail.measured h
  rw [List.length_map] at k e
  have f := Rail.erased P 0 (A.map some)
  have a : Rail.remove (A.map some)=A := by
    simp [Rail.remove,List.filterMap_map,Function.comp_def]
  rw [a] at f
  have eq : Rail.finalPhase P 0 (A.map some)=(Penta.turn P ⟨0,A⟩).write := by
    rw [Rail.finalPhase,a];rfl
  rw [eq] at k
  dsimp only [launch]
  rw [e]
  have g := closed (s:=(Penta.turn P ⟨0,A⟩).write) k (Rail.descend P 0 (A.map some))
  rw [f] at g
  exact g

end Rule30.Penta.Cord
