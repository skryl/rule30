import Rule30.PentaDrumQueue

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

def stateAfter (b c : Bool) (z : Slot) := (b || c) && !z.isSome

theorem emit (h : Ready x s) (P : Tape) (b c : Bool) (z : Slot) (U : Train) :
    ∃y,visit P ⟨x,dual b,(dual c,Rail.frame z)::U⟩=
      (⟨y,dual (stateAfter b c z),U ++ loadSlots c (Rail.children P s z)⟩,b && c)
      ∧ Ready y (Rail.after s z) := by
  obtain ⟨u,d,g⟩ := status h b c z
  have f := runPlain g (Rail.script P z)
  rw [Rail.phase] at f
  have a := Cord.copiedSlot s P z []
  rw [List.append_nil] at a
  refine ⟨_,?_,f⟩
  simp only [visit,hit,d,Rail.wiring,Cord.agree g,a]
  rfl

theorem populated (P : Tape) (s : Digit) (z : Slot) :
    Rail.children P s z≠[] := by simp [Rail.children]

def emptyFlag (b c : Bool) (L : List Slot) :=
  (b || (c && !L.isEmpty)) && (remove L).isEmpty

theorem tick (b c : Bool) (z : Slot) (L : List Slot) :
    emptyFlag (stateAfter b c z) false L=emptyFlag b c (z::L) := by
  cases z <;> cases b <;> cases c <;> simp [emptyFlag,stateAfter,remove]


end Rule30.Penta.Drum
