import Rule30.PentaBridgeTaps
import Rule30.PentaVeilRun

/-! This fixed cyclic table halts exactly when its two input bits
are equal. On every input with at least one high the next generated
symbol is high. Changing that high reverses the logical verdict. -/
namespace Rule30.Penta.Equal
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {x y : Bool}

def program : CTS.Program where
  size := 5
  positive := by decide
  rules i := match i.val with
    | 0 | 1 => [true]
    | 2 => [false,false,true]
    | 3 => [false,true]
    | _ => [false,false]

def initial (x y : Bool) := CTS.initial program [x,y]
def tape (x y : Bool) := line program [x,y]

def changed (x y : Bool) : CTS.Config program :=
  ⟨⟨2,by decide⟩,false::(tape x y 2).tail⟩

theorem empty : tape false false 2=[] := rfl

theorem born (h : (x || y)=true) :
    tape x y 2=true::(if x && y then [true] else []) := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem altered (h : (x || y)=true) :
    let c := iterateSource CTS.next (initial x y) 2
    c.tape=true::(changed x y).tape.tail ∧
      c.phase=(changed x y).phase ∧ (changed x y).tape.head?=some false := by
  cases x <;> cases y <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction

theorem active (h : (x || y)=true) (i : Fin 3) : tape x y i.val ≠ [] := by
  have g : ∀a b : Bool,(a || b)=true → ∀j : Fin 3,tape a b j.val ≠ [] := by decide +kernel
  exact g x y h i

theorem loop (b : Bool) (n : Nat) :
    iterateSource CTS.next (initial b (!b)) (n+7)=iterateSource CTS.next (initial b (!b)) (n+2) := by
  cases b <;> rfl

theorem live (b : Bool) : ∀n, ¬CTS.halted (iterateSource CTS.next (initial b (!b)) n)
  | 0 => by cases b <;> intro h <;> cases h
  | 1 => by cases b <;> intro h <;> cases h
  | 2 => by cases b <;> intro h <;> cases h
  | 3 => by cases b <;> intro h <;> cases h
  | 4 => by cases b <;> intro h <;> cases h
  | 5 => by cases b <;> intro h <;> cases h
  | 6 => by cases b <;> intro h <;> cases h
  | n+7 => by rw [loop];exact live b (n+2)

theorem equal (x y : Bool) :
    Halts CTS.next CTS.halted (initial x y) ↔ x=y := by
  cases x <;> cases y
  · exact iff_of_true ⟨2,rfl⟩ rfl
  · exact iff_of_false (fun ⟨n,h⟩ => live false n h) (by decide)
  · exact iff_of_false (fun ⟨n,h⟩ => live true n h) (by decide)
  exact iff_of_true ⟨17,rfl⟩ rfl

theorem alteredLoop (n : Nat) :
    iterateSource CTS.next (changed true true) (n+7)=
      iterateSource CTS.next (changed true true) (n+2) := rfl

theorem alteredLive : ∀n, ¬CTS.halted (iterateSource CTS.next (changed true true) n)
  | 0 => by intro h;cases h
  | 1 => by intro h;cases h
  | 2 => by intro h;cases h
  | 3 => by intro h;cases h
  | 4 => by intro h;cases h
  | 5 => by intro h;cases h
  | 6 => by intro h;cases h
  | n+7 => by rw [alteredLoop];exact alteredLive (n+2)

theorem counterfactual (h : (x || y)=true) :
    Halts CTS.next CTS.halted (changed x y) ↔ x≠y := by
  cases x <;> cases y
  · contradiction
  · exact iff_of_true ⟨1,rfl⟩ (by decide)
  · exact iff_of_true ⟨1,rfl⟩ (by decide)
  exact iff_of_false (fun ⟨n,h⟩ => alteredLive n h) (by simp)

end Rule30.Penta.Equal
