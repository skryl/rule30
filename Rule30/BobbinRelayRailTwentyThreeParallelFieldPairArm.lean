import Rule30.BobbinLogicTailBoundaryPinBit

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two incoming field markers drive the first site of the same armed command receiver. At the handoff the register is in state zero, the command cell contains the incoming bit and every later ray is exactly the supplied stock.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Arm
open Link

variable {x s : Tape} {n : Nat} {b h : Bool}

def word : Nat := 0x402b8c91c322c6b
def prior := (digits "020202122001212002020122012200212212001212").reverse
def lead (b : Bool) :=
  ((digits "12121220200212201212020202020122012200212")++[if b then cold else hot]).reverse
def armed := label (BoundaryPin.encode 0)

def first (b : Bool) := if b then digits "12121212121220122001220122"
  else digits "1212121212121201220122"
def second (b : Bool) := if b then digits "122001220122012212002121221202020212"
  else digits "12200122012201221201212121220202120"
def third (b : Bool) := if b then digits "2121222020202120021221201221201212120121212012"
  else digits "212122202020212002122120122120012120200202020"

theorem check (b : Bool) :
    examine 13 (word%2^15) [] (register b) (first b)=true ∧
    examine 13 (word/2^15%2^15) [] (first b) (second b)=true ∧
    examine 13 (word/2^30%2^15) [] (second b) (third b)=true ∧
    examine 13 (word/2^45%2^15) [] (third b) ((lead b).reverse++armed)=true ∧
    examine 14 (word/2^45%2^16) [] (third b) prior.reverse=true := by
  cases b <;> decide +kernel

private theorem part {k l : Nat} {u v : Trace} (h : Window x n 61 word.testBit)
    (hn : 2≤n) (e : k+(l+2)≤61) (f : Future x (n+k) u) (r : 4≤u.length)
    (p : examine l (word/2^k%2^(l+2)) [] u v=true) : Future x (n+k+(l+2)) v := by
  have t : Window x (n+k) (l+2) (Nat.testBit (word/2^k%2^(l+2))) := by
    intro j hj
    rw [Nat.add_assoc,h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm k j]
  rw [past_irrelevant r _ _ _ (trace x (n+k) 4)] at p
  exact examine_ok (n:=n+k) (l:=l) (by omega) t rfl f p

def stock (s : Tape) := Rec.concat word.testBit 61 (Repeat.unscan prior s)

theorem drive (hn : 2≤n) (f : Mark x n (register b)) (d : drop x n=stock s) :
    let y := steps x 42
    Mark y (n+60) armed ∧ y (n+60)=b ∧ drop y (n+61)=s := by
  obtain ⟨w,g⟩ := Stage.unpack d
  obtain ⟨q,r,t,v,k⟩ := check b
  have p₁ := part (k:=0) (l:=13) (v:=first b) w hn (by decide) f.future
    (by cases b <;> decide) (by rw [Nat.pow_zero,Nat.div_one];exact q)
  have p₂ := part (k:=15) (l:=13) w hn (by decide) p₁ (by cases b <;> decide) r
  have p₃ := part (k:=30) (l:=13) w hn (by decide) p₂ (by cases b <;> decide) t
  obtain ⟨e,m⟩ := Live.split (part (k:=45) (l:=13) w hn (by decide) p₃
    (by cases b <;> decide) v)
  have z := part (k:=45) (l:=14) w hn (by decide) p₃ (by cases b <;> decide) k
  have u : trace (steps x 42) (n+61) 42=prior :=
    (Live.split (u:=prior) (a:=[]) (by rw [List.append_nil];exact z)).1
  rw [At,show (lead b).length=42 by cases b <;> rfl] at e
  rw [show (lead b).length=42 by cases b <;> rfl] at m
  refine ⟨⟨m⟩,?_,?_⟩
  · change drop (steps x 42) (n+60) 0=b
    have a : ∀i<1,drop x (n+60) i=(word/2^60).testBit i := by
      intro i l
      rw [drop,Nat.add_assoc,w _ (by omega),Nat.testBit_div_two_pow,Nat.add_comm 60 i]
    rw [Repeat.before,e,fillLocalMany a (lead b) 0 (by decide),Repeat.many_ok]
    cases b <;> decide +kernel
  · rw [Repeat.before,u,g,Repeat.packed]

end Arm

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
