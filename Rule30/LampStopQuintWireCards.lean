import Rule30.LampStopQuintWireLink
import Rule30.LampStopQuintReceiver
import Rule30.LampStopQuintBinaryPin

/-!
An adapter carries a one-cell Quint branch into a binary instruction
port. Three ten-tick cards feed a 16-site card. After a further twelve
ticks the command is the incoming bit XOR an independent operand, and
the register itself retains the incoming bit.
-/
namespace Rule30.LampStop.Quint.Wire
open HiddenTile
open Ruler (frame)
open Restart (under)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 100000000

def first (b : Bool) : Word :=
  if b then ⟨0x1183,0xfb33b⟩ else ⟨0x02c3,0xeec3b⟩
def second (b : Bool) : Word :=
  if b then ⟨0x2a27,0xbe3b3⟩ else ⟨0x23f7,0x3e3e3⟩
def wide (b : Bool) : Word :=
  if b then ⟨0xa6b1,0xb83eef⟩ else ⟨0x594d,0x3b0fbb⟩
def kept (b : Bool) : State := if b then 4 else 0
def pin (b d : Bool) := 2*(Binary.head (kept b)).bits+d.toNat

theorem first_valid (b : Bool) : Good (first b) := by
  apply Verify.valid
  cases b <;> decide +kernel

theorem second_valid (b : Bool) : Good (second b) := by
  apply Verify.valid
  cases b <;> decide +kernel

theorem first_link (b : Bool) :
    Link (initial (branch false)) (initial (branch b)) (first false) (first b) := by
  apply Bridge.link
  cases b <;> decide +kernel

theorem second_link (b : Bool) :
    Link (first false) (first b) (second false) (second b) := by
  apply Bridge.link
  cases b <;> decide +kernel

theorem third_link (b : Bool) :
    agrees (second false) (second b) 10 16 (wide false).bits (wide b).bits=true := by
  cases b <;> decide +kernel

theorem fourth_link (b o : Bool) :
    agrees (wide false) (wide b) 12 15 (pin false o) (pin b (b ^^ o))=true := by
  cases b <;> cases o <;> decide +kernel

def plate (j : Int) (b : Bool) (y : Row) : Row := fun i =>
  if i<j-15 then under (wide b).clock (j-3) 12 y i
  else if i≤j then (wide b).bits.testBit (i-(j-15)).toNat else false

variable {j : Int} {x y : Row} {b : Bool}

theorem plate_sites (h : Fits x j (plate j b y)) : Strip x (j-15) 16 (wide b).bits := by
  intro i l
  rw [h _ (by omega),plate,if_neg (by omega),if_pos (by omega),
    show (j-15+↑i-(j-15)).toNat=i by omega]

private theorem certified (b : Bool) :
    (wide b).bits<2^16 ∧
    Borrow.Toggle.Verify.test (wide b) 17 0 [(wide b).bits,2^16+(wide b).bits] 12=true := by
  cases b <;> decide +kernel

theorem plate_step (h : Fits x j (plate j b y)) :
    Fits (run x 12) (j-4) y := by
  have z := plate_sites h
  have v := certified b
  intro i l
  refine Receiver.restore (j:=j-3) (a:=(wide b).clock) ?_ ?_ i (by omega)
  · intro r u
    rw [h _ (by omega),plate,if_pos (by omega)]
  intro r u
  rw [show j-3-↑(12:Nat)=j-2-13 by omega]
  rcases z.branch with g|g <;> rw [Nat.mod_eq_of_lt v.1] at g
  · have a : Strip (frame x 0) (j-2-13) 17 (wide b).bits := by
      rw [Ruler.origin,show j-2-13=j-15 by omega]
      exact g
    exact Verify.sound a (by simp) (by decide) v.2 r (by omega) (by omega)
  have a : Strip (frame x 0) (j-2-13) 17 (2^16+(wide b).bits) := by
    rw [Ruler.origin,show j-2-13=j-15 by omega]
    exact g
  exact Verify.sound a (by simp) (by decide) v.2 r (by omega) (by omega)

end Rule30.LampStop.Quint.Wire
