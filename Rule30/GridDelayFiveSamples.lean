import Rule30.GridDelayFiveGate

/-!
All sixteen inputs to the local reversible gate occur on one
unaltered five-cell orbit. They are distributed among several
positions in the blank gap and recur with a common period.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)
open HiddenTile (Strip)
open Receiver (evolved)

def label (d p q z : Bool) := 8*d.toNat+4*p.toNat+2*q.toNat+z.toNat

def choiceDate (n : Nat) : Fin 7 :=
  match n with
  | 0 | 5 | 10 => 3
  | 1 => 1
  | 2 | 4 | 8 | 9 => 0
  | 3 | 6 | 12 => 2
  | 11 => 4
  | 13 => 5
  | _ => 6

def date (a : Fin 7) : Nat :=
  match a.val with
  | 0 => 32
  | 1 => 64
  | 2 => 96
  | 3 => 128
  | 4 => 768
  | 5 => 1024
  | _ => 2048

def position (n : Nat) : Nat :=
  match n with
  | 0 | 8 | 9 | 12 => 16
  | 1 | 2 | 3 => 18
  | 4 | 6 => 17
  | 5 => 13
  | 7 => 4
  | 10 => 12
  | 11 => 8
  | 13 => 5
  | _ => 3

def later (n : Nat) : Nat := if n=9 ∨ n=15 then 1 else 0

def sample (a : Fin 7) : Nat :=
  match a.val with
  | 0 => 0xf8011a8f
  | 1 => 0xf8009bb3
  | 2 => 0xf80197b3
  | 3 => 0xf80015b1
  | 4 => 0xf800017d
  | 5 => 0xf8000034
  | _ => 0xf800000e

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem checked : ∀ a, evolved (date a) 0xf8000000=sample a ∧ date a%8=0 := by
  decide +kernel

theorem repeated (a : Fin 7) (m : Nat) :
    let y := frame seed (date a+8*2^26*m)
    Strip y (-28) 32 (sample a) ∧ mark y := by
  have g : Strip seed (-28) (32+2*date a) 0xf8000000 := by
    intro j _
    by_cases b : j<32
    · have u : ∀ k : Fin 32,seed (-28+↑k.val)=(0xf8000000:Nat).testBit k.val := by decide
      exact u ⟨j,b⟩
    rw [start.2 _ (by omega)]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xf8000000<2^32 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  have f := Receiver.cone g (date a)
  rw [Nat.add_sub_cancel,(checked a).1] at f
  refine ⟨?_,(marker _).mpr (by have := (checked a).2;omega)⟩
  intro j l
  exact (rays.right 26 (date a) m (by have := (depth 26).2;omega)).trans (f j l)

set_option maxHeartbeats 3000000 in
theorem cases16 : ∀ d p q z,
    let n := label d p q z
    let x := sample (choiceDate n)
    let j := position n
    let y := evolved (2*later n) x
    3≤j ∧ j≤18 ∧ later n<2 ∧
    (∀ i : Fin 32,j<i.val → i.val<27 → x.testBit i.val=false) ∧
    y.testBit j=d ∧ y.testBit (j-1)=p ∧ y.testBit (j-2)=q ∧ y.testBit (j-3)=z := by
  decide +kernel

end Rule30.Grid.DelayWord.Five
