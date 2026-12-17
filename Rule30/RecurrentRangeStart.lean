import Rule30.RecurrentRangeCycle

/-!
One row template and two independent raw bits.  The mode is installed
at 15,227 and the data at 21,558.  All other positions are fixed.
-/
namespace Rule30.Recurrent.Range
open Packet Routing.Op

def input (a b : Bool) :=
  let z := pattern false true
  let p := if a then z ^^^ (1 <<< mode) else z
  if b then p else p ^^^ (1 <<< latch)

def start (a b : Bool) : Row := seed size (input a b)

theorem installed (a b : Bool) :
    start a b mode=a ∧ start a b latch=b := by
  have p : ∀ u v, (input u v).testBit mode=u ∧ (input u v).testBit latch=v := by
    decide +kernel
  have g := seed_word size (input a b)
  simpa only [Int.zero_add,start] using
    And.intro ((g mode (by decide)).symm.trans (p a b).1)
      ((g latch (by decide)).symm.trans (p a b).2)

theorem common (a b c d : Bool) (i : Int) (u : i≠mode) (v : i≠latch) :
    start a b i=start c d i := by
  unfold start seed
  split
  · rfl
  split
  · have h : i.toNat≠mode := by omega
    have l : i.toNat≠latch := by omega
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [input,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,h,l,
        Ne.symm h,Ne.symm l]
  rfl

theorem beginning (a b : Bool) :
    Block.Board ⟨size,input a b⟩ (start a b) :=
  ⟨seed_left _ _,seed_word _ _⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem joint : verify (code true true) 2336 ⟨size,input true false⟩=true := by
  decide +kernel

theorem entered (a b : Bool) :
    Ready (frame (start a b) 2336) a b := by
  have h := beginning a b
  cases a with
  | false =>
    cases b with
    | false =>
      have r : Ready (frame (start false false) 32) false false :=
        (h.travelled 32).trim (writes false true)
      rw [show 2336=32+16*144 by decide,frame_add]
      exact r.forever 144
    | true =>
      have r : Ready (start false true) false true := h
      exact r.forever 146
  | true =>
    cases b with
    | false => exact (h.travelled 2336).trim (checked joint)
    | true => exact (h.travelled 2336).trim (disable true |> checked)

theorem physical (a b : Bool) (n : Nat) :
    let t := 30368+208*n
    let r := 14016+96*(n:Int)
    run (start a b) t (↑mode-r)=a ∧
    run (start a b) t (↑latch-r)=(a || (b ^^ decide (n%2=1))) := by
  have e := ((entered a b).forever n).shows
  rw [read,←frame_add,frame,frame,
    show 13*(2336+16*n)=30368+208*n by omega,
    show 6*↑(2336+16*n:Nat)=14016+96*(n:Int) by omega] at e
  exact Prod.mk.inj e

end Rule30.Recurrent.Range
