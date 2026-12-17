import Rule30.BobbinSeamRaw

/-! The head at command 1913 and all remaining bits are checked in the kernel. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

private def bits (s : String) : Word := s.toList.map (· == '1')

def suffix : Nat → Word
  | 0 => bits "0010000100010000010000100001100010000100001000010010000001000010000100010000010000100"
  | 1 => bits "10100000010001000001000010000100000100001000"
  | _ => bits "11000"

def decision (a b : Bool) : Word := (a ^^ b)::suffix (a.toNat+b.toNat)
def tick := 1913

theorem observed (a b : Bool) :
    line source (input a b) tick=decision a b := by
  have e : look 28 0 tick (input a b)=some (decision a b) := by
    cases a <;> cases b <;> decide +kernel
  have d := look.correct (w:=input a b) (t:=0) rfl e
  rwa [Nat.zero_add] at d

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
