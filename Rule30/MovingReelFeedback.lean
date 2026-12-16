import Rule30.MovingReelBridge

/-! Two Rule 110 layers on a single unedited Rule 30 orbit. The second
test compares separate orbits with just the first output inverted. -/
namespace Rule30.MovingReel
open Packet

def start (a b c u v s : Bool) : Row :=
  fun i => if -132≤i ∧ i<52 then (seed a b c u v s).testBit (i+132).toNat else false

theorem installed (a b c u v s : Bool) : Ready (start a b c u v s) a b c u v s := by
  intro i l
  rw [start,if_pos (by omega)]
  congr 1
  omega

variable {x : Row} {a b c u v s : Bool}

theorem Ready.fresh (h : Ready x a b c u v s) :
    Has (run x 77) (-55) 31 (gate (rule a b c) u v s) := by
  have e := h.returned false
  have q : edit (run x 11) false=run x 11 := by
    funext i
    simp [edit]
  rw [q,←run_add,Bool.xor_false] at e
  exact e

private theorem readAgain {y : Row} {f : Bool} (h : Has y (-55) 31 (gate f u v s)) :
    run y 11 (-32)=rule f u v := by
  rw [show (-32:Int)=(-55:Int)+23 by decide]
  exact emit h

theorem Ready.second (h : Ready x a b c u v s) :
    run x 88 (-32)=rule (run x 11 (-1)) u v := by
  rw [h.first,show 88=77+11 by decide,run_add]
  exact readAgain h.fresh

theorem Ready.after (h : Ready x a b c u v s) :
    Has (run x 92) (-40) 7 (data u v s) := by
  rw [show 92=77+15 by decide,run_add,show (-40:Int)=(-55:Int)+15 by decide]
  exact shift h.fresh

theorem Ready.flipped (h : Ready x a b c u v s) :
    run (edit (run x 11) true) 77 (-32)=rule (!(run x 11 (-1))) u v := by
  rw [h.first,show 77=66+11 by decide,run_add]
  have t := readAgain (h.returned true)
  simpa only [Bool.xor_true] using t

theorem Ready.influence (h : Ready x a b c u v s) :
    run (edit (run x 11) true) 77 (-32)≠run x 88 (-32) ↔ u=true ∧ v=true := by
  rw [h.flipped,h.second]
  exact (show ∀ f j k : Bool, rule (!f) j k≠rule f j k ↔ j=true ∧ k=true by decide)
    _ _ _

theorem feedback (a b c u v s : Bool) :
    let x := start a b c u v s
    run x 11 (-1)=rule a b c ∧ run x 88 (-32)=rule (rule a b c) u v := by
  have h := installed a b c u v s
  exact ⟨h.first,h.second.trans (by rw [h.first])⟩

end Rule30.MovingReel
