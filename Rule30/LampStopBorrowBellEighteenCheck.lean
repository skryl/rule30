import Rule30.LampStopBorrowBellEighteenTrace
import Rule30.LampStopQuintWireLink
import Rule30.LampStopQuintReceiver

/-!
Two stationary words retain different states under one western preparation.
The boundary checks include every possible continuation on the east.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open HiddenTile
open Ruler (frame)
open Restart (under)
open Toggle (Word canonical)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 100000000

def seed : Pair := (0x3ae5e,0x3af7e)
def word (b : Bool) : Word :=
  if b then ⟨0x2aa6a,0xcc0ceeeee⟩ else ⟨0xa46a,0xeeeeeeeee⟩
def pin (b : Bool) : Word :=
  if b then ⟨0x155d5,0x33033bbbb⟩ else ⟨0x15555,0x3bbbbbbbb⟩

def stock (i : Int) := (seek seed (-18-i).toNat).1.testBit 0
def board (b : Bool) : Row := fun i =>
  if i< -17 then stock i else (word b).bits.testBit (i+17).toNat
def Fits (x y : Row) := ∀i,i≤0 → x i=y i

def checks (w : Word) (k m t : Nat) :=
  w.bits<2^k ∧ t<k+m ∧ Toggle.Verify.test w (k+m) 0
    ((List.range (2^m)).map fun i => 2^k*i+w.bits) t=true

theorem valid (b : Bool) : checks (word b) 18 (if b then 5 else 3) 18 := by
  unfold checks
  cases b <;> decide +kernel

theorem pin_valid (b : Bool) : checks (pin b) 17 (if b then 5 else 1) 17 := by
  unfold checks
  cases b <;> decide +kernel

theorem pin_link (b : Bool) :
    Quint.Wire.agrees (pin false) (pin b) 17 18 (word false).bits (word b).bits=true := by
  cases b <;> decide +kernel

def slot (w : Word) (k : Nat) (y : Row) : Row := fun i =>
  if i<1-↑k then under w.clock 1 k y i
  else w.bits.testBit (i-(1-↑k)).toNat

variable {x y : Row} {w : Word} {k m t : Nat} {b : Bool}

theorem sites (b : Bool) : Strip (board b) (-17) 18 (word b).bits := by
  intro i _
  rw [board,if_neg (by omega),show (-17+↑i+17:Int).toNat=i by omega]

theorem slot_sites (h : Fits x (slot w k y)) : Strip x (1-↑k) k w.bits := by
  intro i l
  rw [h _ (by omega),slot,if_neg (by omega),show (1-↑k+↑i-(1-↑k):Int).toNat=i by omega]

theorem advance (v : checks w k m k) (h : Fits x (slot w k y)) : Fits (run x k) y := by
  have z := slot_sites h
  have d : ∀i,i<1 → run x k i=y i := by
    apply Quint.Receiver.restore (a:=w.clock)
    · intro i p
      rw [h _ (by omega),slot,if_pos p]
    intro r u
    rw [show (1:Int)-↑k=1-↑k+13-13 by omega]
    obtain ⟨p,n,g⟩ := Restart.packed x 1 m
    have a := Pace.join (j:=1) (l:=k) z g v.1
    have c : Strip (frame x 0) (1-↑k+13-13) (k+m) (2^k*p+w.bits) := by
      rw [Ruler.origin,show (1:Int)-↑k+13-13=1-↑k by omega]
      exact a
    exact Quint.Verify.sound c (List.mem_map.mpr ⟨p,List.mem_range.mpr n,rfl⟩)
      v.2.1 v.2.2 r (by omega) (by omega)
  exact fun i l=>d i (by omega)

end Rule30.LampStop.Borrow.Bell.Eighteen
