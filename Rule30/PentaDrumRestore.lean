import Rule30.PentaDrumGuard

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

/-- Copy five wires of the saved state to move to zero. -/
def down (w : Frame) : Word :=
  [(pair w 1).2,(pair w 3).2,(pair w 0).1,(pair w 4).2,(pair w 3).2]

theorem cleared (s : Digit) : eval (down (Rail.frame (some s))) s=0 := by
  decide +revert +kernel

theorem raised (s : Digit) : eval (Cord.pins (Rail.frame (some s))) 0=s := by
  rw [←Cord.standard,Cord.returns]

def check (x : Row) (old mark : Pair) (w : Frame) : (Row × Pair) × Pair × Pair :=
  let mem := Cord.saved x
  let zero := runBits (Cord.passed x) (down mem)
  let out := examine zero old mark w
  let fresh := gate out.1.1 mark (dual true)
  ((runBits fresh.1 (Cord.pins mem),out.1.2),out.2,fresh.2)

theorem status (h : Ready x s) (b c : Bool) (z : Slot) :
    ∃y,check x (dual b) (dual c) (Rail.frame z)=
      ((y,dual ((b || c) && !z.isSome)),dual (b && c),dual c) ∧ Ready y s := by
  obtain ⟨a,g⟩ := Cord.saving h
  have low := runPlain g (down (Rail.frame (some s)))
  rw [cleared] at low
  obtain ⟨v,e,f⟩ := monitor low b c z
  obtain ⟨u,d,g'⟩ := once f c true
  rw [Bool.and_true] at d
  have hi := runPlain g' (Cord.pins (Rail.frame (some s)))
  rw [raised] at hi
  refine ⟨_,?_,hi⟩
  simp only [check,runBits,a,e,d]


end Rule30.Penta.Drum
