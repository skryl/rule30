import Rule30.TrackSpoolQuotientDelayDigits
import Rule30.TrackSpoolQuotientDelayOrderDecode

/-!
A generated arrival delay drives the next instruction. The low bits
become individual physical operands. The third bit selects which of
the first two appears at the output. Changing only that generated
selector reverses the choice. The ordinary orbit also applies a
controlled toggle with an inverted output to the fourth bit.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Select
open HiddenTile
open HiddenFollow.Phase
open Ruler (frame)
open Relay (put)
open Digits (table)

def seed (d : Nat) := 4096*State.low.code+table d
def advance (q : Nat) : Nat → Nat
  | 0 => q
  | t+1 => tick (advance q t)
def inner (d : Nat) := advance (seed d) 8
def choose (a b e : Bool) := if e then b else a
def switch (d : Nat) (e : Bool) := choose (d.testBit 0) (d.testBit 1) e
def tandem (d : Nat) := !(d.testBit 3 ^^ (d.testBit 2 && d.testBit 1))

theorem checked : ∀d : Fin 16,
    table d.val<4096 ∧
    (inner d.val).testBit 3=d.val.testBit 2 ∧
    (inner d.val).testBit 4=d.val.testBit 1 ∧
    (inner d.val).testBit 6=(!d.val.testBit 0) ∧
    (advance (inner d.val) 5).testBit 2=switch d.val (d.val.testBit 2) ∧
    (advance (inner d.val) 7).testBit 0=tandem d.val ∧
    ∀e : Bool,(advance (Cascade.change (inner d.val) 3 e) 5).testBit 2=switch d.val e := by
  decide +kernel

theorem outputs (d : Nat) :
    table d<4096 ∧
    (inner d).testBit 3=d.testBit 2 ∧
    (inner d).testBit 4=d.testBit 1 ∧
    (inner d).testBit 6=(!d.testBit 0) ∧
    (advance (inner d) 5).testBit 2=switch d (d.testBit 2) ∧
    (advance (inner d) 7).testBit 0=tandem d ∧
    ∀e : Bool,(advance (Cascade.change (inner d) 3 e) 5).testBit 2=switch d e := by
  have c := checked ⟨d%16,by omega⟩
  have z (i : Nat) (l : i<4) : (d%16).testBit i=d.testBit i := by
    change (d%2^4).testBit i=_
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  have u : table (d%16)=table d := by
    rw [table,table,Digits.stamp,Digits.stamp,show 90*(d%16)%32=90*d%32 by omega]
  simp only [inner,seed,switch,tandem,u,z 0 (by decide),z 1 (by decide),z 2 (by decide),
    z 3 (by decide)] at c
  exact c

variable {x z : Row} {j : Int} {A d k m : Nat}

theorem steps (h : Strip x j k m) (r : Nat) :
    Strip (frame x r) j (k-2*r) (advance m r) := by
  induction r with
  | zero => rw [Ruler.origin,advance];exact h
  | succ r ih => rw [advance,show k-2*(r+1)=k-2*r-2 by omega];exact ih.next

theorem gate (h : Strip x (j-12) 16 (inner d)) :
    x (j-9)=d.testBit 2 ∧ x (j-8)=d.testBit 1 ∧ x (j-6)=(!d.testBit 0) ∧
    frame x 5 (j-10)=choose (!x (j-6)) (x (j-8)) (x (j-9)) ∧
    frame x 7 (j-12)=tandem d ∧
    ∀e : Bool,frame (put x (j-9) e) 5 (j-10)=choose (!x (j-6)) (x (j-8)) e := by
  obtain ⟨_,a,b,c,l,r,f⟩ := outputs d
  have a1 : x (j-9)=d.testBit 2 := by rw [show j-9=j-12+↑(3:Nat) by omega];exact (h 3 (by decide)).trans a
  have a2 : x (j-8)=d.testBit 1 := by rw [show j-8=j-12+↑(4:Nat) by omega];exact (h 4 (by decide)).trans b
  have a3 : x (j-6)=(!d.testBit 0) := by rw [show j-6=j-12+↑(6:Nat) by omega];exact (h 6 (by decide)).trans c
  rw [a1,a2,a3,Bool.not_not]
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · rw [show j-10=j-12+↑(2:Nat) by omega];exact ((steps h 5) 2 (by decide)).trans l
  · simpa using ((steps h 7) 0 (by decide)).trans r
  intro e
  have g := Cascade.edit h 3 e
  rw [show j-12+↑(3:Nat)=j-9 by omega] at g
  change frame (Cascade.set x (j-9) e) 5 (j-10)=switch d e
  rw [show j-10=j-12+↑(2:Nat) by omega];exact ((steps g 5) 2 (by decide)).trans (f e)

theorem ready (a : Bridge.Arrival x j 24 .low (A+3060*d))
    (e : ∀i,i<j → x i=Digits.install z j A i) :
    Strip (frame x (A+3060*d+8)) (j-12) 16 (inner d) := by
  have v := Pace.join (l:=12) (Digits.read a e) a.2.1 (outputs d).1
  rw [Ruler.add]
  exact steps v 8

end Rule30.TrackSpool.Quotient.Delay.Select
