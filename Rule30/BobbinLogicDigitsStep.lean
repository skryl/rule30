import Rule30.BobbinLogicDigitsAffine

/-! A fixed 110 sweeps per simulated command. The two count updates
are run in parallel on the same actual queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word takeOne)
open Drift (Sends flat)
open Reel (ticks)
open Action (rep)
set_option Elab.async false

/-- Convert zeros to fours, then use Scale's division route with the
final phase changed to zero. Five pulses become exactly one pulse. -/
def divide : Tape := [4,3,2,4,4,4,4,4,0,0,4,1,4,0,0,1,2,2,4,1,1,4,4,1,3,4,4,4,4,4,4,4,4,3,3,0]

theorem one_fifth : Sends divide (ticks 0 5) divide [0] := by
  apply Reel.sound
  decide +kernel

theorem fifth (n : Nat) : Sends divide (ticks 0 (5*n)) divide (ticks 0 n) := by
  rw [ticks,rep.mul]
  exact Scale.copies one_fifth n

def quotient (f : Form) : Form :=
  .join (.join (constant 74 (translate (flat 36) divide)) f)
    (constant 74 (translate divide (flat 36)))

theorem quotient_ok {w : Word} {f : Form} {n : Nat}
    (h : Sends (flat 74) (eval w f) (flat 74) (ticks 0 (5*n))) :
    Sends (flat 110) (eval w (quotient f)) (flat 110) (ticks 0 n) := by
  have a := ((constant_ok w 74 (translate (flat 36) divide)).join h).join
    (constant_ok w 74 (translate divide (flat 36)))
  have e : (flat 36).length = divide.length := rfl
  have b := ((Drift.realizes _ _ [] e).join (fifth n)).join
    (Drift.realizes _ _ [] e.symm)
  rw [List.nil_append,List.append_nil] at b
  exact a.thenRun b

def nextHead (a : Word) := quotient (.join (keep 74 .head) (affine (factor a) add))
def nextSize (a : Word) := quotient (affine (scale a) pad)

theorem update_head (a w : Word) :
    Sends (flat 110) (eval w (nextHead a)) (flat 110) (ticks 0 (first (takeOne a w))) := by
  have h := (keep_ok (f:=.head) (w:=w) (n:=first w) rfl 74).join
    (affine_ok w (factor a) add)
  rw [←Reel.ticks_add,←Nat.add_assoc,next_first] at h
  exact quotient_ok h

theorem update_size (a w : Word) :
    Sends (flat 110) (eval w (nextSize a)) (flat 110) (ticks 0 (place (takeOne a w))) := by
  have h := affine_ok w (scale a) pad
  rw [next_place] at h
  exact quotient_ok h

def lift (a : Word) : Form → Form
  | .literal u => constant 110 u
  | .head => nextHead a
  | .size => nextSize a
  | .join f g => .join (lift a f) (lift a g)

theorem lift_ok (a w : Word) (f : Form) :
    Sends (flat 110) (eval w (lift a f)) (flat 110) (eval (takeOne a w) f) := by
  induction f with
  | literal u => exact constant_ok ..
  | head => exact update_head a w
  | size => exact update_size a w
  | join f g i j => exact i.join j

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
