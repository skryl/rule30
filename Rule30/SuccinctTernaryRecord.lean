import Rule30.ComplexityJoinBoard
import Rule30.SuccinctWord

/-!
A single record of a ternary-carry adder on three binary streams.

Five Prime marker states suffice. The first ten fields accumulate the
sum modulo four. One marker bit gives parity. Nine more fields read a
and b again and restore the full carry, including the distinction
between totals zero and four and between one and five. No input pin
contains a sum, carry or decision about two operands.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

abbrev Index := Fin 3
abbrev Value := Index → Bool
abbrev Stream := Nat → Value

def triple (a b d : Bool) : Value := fun i => if i=0 then a else if i=1 then b else d

def total (c : Fin 3) (r : Value) := c.val+(r 0).toNat+(r 1).toNat+(r 2).toNat

def out (c : Fin 3) (r : Value) : Fin 3 := ⟨total c r / 2,by
  unfold total
  have a := Bool.toNat_le (r 0)
  have b := Bool.toNat_le (r 1)
  have d := Bool.toNat_le (r 2)
  omega⟩

def low (c : Fin 3) (r : Value) := decide (total c r%2=1)

def incoming (s : Stream) : Nat → Fin 3
  | 0 => 0
  | j+1 => out (incoming s j) (s j)

def answer (s : Stream) (j : Nat) := low (incoming s j) (s j)

/-- Initial, middle and final labels use only what the fixed fields need. -/
def state (c : Fin 3) : Fin 5 := if c=0 then 2 else if c=1 then 0 else 1

def residue (n : Nat) : Fin 5 :=
  match n%4 with
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | _ => 1

def first : Script Index := [(.low,.z),(.low,.x 0),(.low,.x 0)]
def second : Script Index := [(.perm,.x 1),(.perm,.x 1),(.perm,.x 1)]
def third : Script Index := [(.perm,.o),(.perm,.x 2),(.perm,.x 2),(.perm,.x 2)]
def front := first ++ second ++ third

def refineA : Script Index := [(.perm,.z),(.high,.o),(.perm,.z),(.perm,.x 0),(.perm,.x 0)]
def refineB : Script Index := [(.perm,.x 1),(.low,.z),(.perm,.z),(.low,.z)]
def back := refineA ++ refineB
def record := front ++ back

theorem sizes : SelectMap.width front=89152 ∧ SelectMap.charge front=5254 ∧
    SelectMap.width record=173282 ∧ SelectMap.charge record=10212 := by decide +kernel

theorem transition (c : Fin 3) (r : Value) :
    SelectMap.execute r front (state c)=residue (total c r) ∧
    SelectMap.execute r record (state c)=state (out c r) ∧
    (low c r).toNat+2*(out c r).val=total c r := by
  have t : ∀c : Fin 3,∀a b d : Bool,
      let r := triple a b d
      SelectMap.execute r front (state c)=residue (total c r) ∧
      SelectMap.execute r record (state c)=state (out c r) ∧
      (low c r).toNat+2*(out c r).val=total c r := by decide +kernel
  have e : triple (r 0) (r 1) (r 2)=r := by
    funext i
    have l : ∀i : Index,i=0 ∨ i=1 ∨ i=2 := by decide
    rcases l i with e|e|e <;> rw [e] <;> rfl
  have h := t c (r 0) (r 1) (r 2)
  rw [e] at h
  exact h

end Rule30.Succinct.Ternary
