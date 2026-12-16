import Rule30.QueueDialBatonChild

/-! A literal Cord seed, the actual paired child output and the exiting Dwell phase on the same unedited orbit. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}

def start (P : Tape) (j : Nat) := Rail.width P*j
def entering (P A : Tape) := Five.eval (Cord.input P A) 0
def row (P D : Tape) (j : Nat) := stepBy (Cord.seed P D) (start P j)
def written (P D : Tape) (j : Nat) := Rail.output P (row P D j)
def produced (P A : Tape) (z : Digit) := Rail.children P (entering P A) (some z)
def resting (P D : Tape) := row P D D.length

theorem layout (P D : Tape) :
    (∀i< -↑(Cord.size P D), Cord.seed P D i=Recurrent.ground (i-92)) ∧
    (∀i>7,Cord.seed P D i=false) :=
  ⟨Cord.west P D,Cord.east P D⟩

theorem size (P A : Tape) : (Cord.input P A).length=start P A.length := by
  rw [Cord.input,Rail.size,List.length_map,start]

theorem join (P A B : Tape) : Cord.input P (A++B)=Cord.input P A++Cord.input P B := by
  simp only [Cord.input,Rail.commands,Rail.weave,List.map_append,List.flatMap_append]

theorem initial (P A B : Tape) (z : Digit) :
    Live (row P (A++z::B) A.length) (Rail.script P (some z)++Cord.input P B) profile (entering P A) := by
  have h := Cord.mounted P (A++z::B)
  rw [join] at h
  have g : Cord.input P (z::B)=Rail.script P (some z)++Cord.input P B := by
    rw [Cord.input,List.map_cons,Rail.head];rfl
  rw [g] at h
  have f := h.execute
  rw [size] at f
  exact f

theorem emitted (P A B : Tape) (z : Digit) :
    written P (A++z::B) A.length=(produced P A z).map Rail.frame :=
  Rail.single (initial P A B z)

theorem final (P D : Tape) : Ready (resting P D) (entering P D) := by
  have h := (Cord.mounted P D).finish
  rw [size] at h
  exact h

theorem endPhase (P A B : Tape) (z : Digit) (h : settled P B) :
    entering P (A++z::B)=Rail.after (entering P A) (some z) := by
  have g : Cord.input P (z::B)=Rail.script P (some z)++Cord.input P B := by
    rw [Cord.input,List.map_cons,Rail.head];rfl
  rw [entering,join,g,Five.compose,Five.compose,Rail.phase,h]
  rfl

theorem activePair (P A B : Tape) (z : Digit) (h : settled P B) (i : Nat)
    (g : (produced P A z)[i]?=some (some r)) :
    (written P (A++z::B) A.length)[i]?=some (Rail.frame (some r)) ∧
    entering P (A++z::B)+adjust P i=r := by
  constructor
  · rw [emitted,List.getElem?_map,g];rfl
  rw [endPhase P A B z h]
  exact (active _ _ _ g).2.symm

end Rule30.Penta.Dial.Baton
