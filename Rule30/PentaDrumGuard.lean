import Rule30.PentaDrumFold

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

def examine (x : Row) (old mark : Pair) (w : Frame) : (Row × Pair) × Pair :=
  let a := gate x old mark
  let b := gate a.1 (swap old) (swap mark)
  (absorb (b.1,swap b.2) w,a.2)

/-- The head marker reports the previous generation and clears its result.
The empty flag is always sampled at the same offset, even on ordinary slots. -/
theorem monitor (h : Ready x 0) (b c : Bool) (z : Slot) :
    ∃y,examine x (dual b) (dual c) (Rail.frame z)=
      ((y,dual ((b || c) && !z.isSome)),dual (b && c)) ∧ Ready y 0 := by
  obtain ⟨u,ha,hu⟩ := once h b c
  obtain ⟨v,hb,hv⟩ := once hu (!b) (!c)
  obtain ⟨y,hc,hy⟩ := fold hv z (b || c)
  have flip : dual (!(!b && !c))=dual (b || c) := by
    cases b <;> cases c <;> rfl
  refine ⟨y,?_,hy⟩
  simp only [examine,ha,invert,hb,flip,hc]


end Rule30.Penta.Drum
