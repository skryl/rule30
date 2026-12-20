import Rule30.GridRevisitMajorityCarry

/-!
Signed unit commands on N = twice the pulse count plus the marker. The raw cell at the next cut also tests the updated number for zero.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

def number (i : Nat) (b : Bool) := 2*i+b.toNat
def bit (k : Nat) := decide (k%2=1)
def Holds (x : Tape) (n k : Nat) := Running x n (k/2) (bit k)
def unit (neg a : Bool) (k : Nat) :=
  if neg then k-a.toNat else k+a.toNat
def legal (neg a : Bool) (k : Nat) := neg=true → a.toNat≤k

theorem recover (k : Nat) : number (k/2) (bit k)=k := by
  unfold number bit
  by_cases l : k%2=1 <;> simp [l] <;> omega

theorem lowBit (i : Nat) (b : Bool) : bit (number i b)=b := by
  cases b <;> simp [number,bit] <;> omega

theorem held (h : Running x n i b) : Holds x n (number i b) := by
  rw [Holds,lowBit,show number i b/2=i by cases b <;> simp [number] <;> omega]
  exact h

theorem result (neg a : Bool) (k : Nat) (l : legal neg a k) :
    number (k/2+gain neg a (bit k)) (bit k ^^ a)=28+unit neg a k := by
  have q := recover k
  generalize bit k=b at *
  cases neg <;> cases a <;> cases b <;>
    simp [legal,unit,gain,number] at * <;> omega

theorem delay (h : Holds x n (2*j+k)) (d : drop x n=s) :
    Holds (steps x (12*j)) n k ∧ drop (steps x (12*j)) n=fillTrace (stack j) s := by
  rw [Holds,show (2*j+k)/2=j+k/2 by omega,show bit (2*j+k)=bit k by
    unfold bit;rw [show (2*j+k)%2=k%2 by omega]] at h
  exact ⟨h.delay,by rw [Repeat.before,show trace _ _ _=stack j from h.pulses.split.1,d]⟩

theorem operate (hn : 2≤n) (h : Holds x n k) (d : drop x n=load neg a (reserve 14 s))
    (l : legal neg a k) :
    Holds (steps x 168) (n+246) (unit neg a k) ∧ drop (steps x 168) (n+246)=s := by
  obtain ⟨r,p⟩ := pass hn h d
  have z := held r
  rw [result _ _ k l] at z
  have e := delay (j:=14) z p
  rw [reserve,Repeat.packed] at e
  exact e

private theorem high (v : Trace) (p : Future x n ((digits "12002").reverse++v)) :
    steps x 5 n=(!x n) := by
  have e := congrFun (Repeat.before x n 5) 0
  rw [show trace (steps x 5) n 5=digits "12002" from (Live.split p).1,drop,Nat.add_zero,
      show digits "12002"=[warm,hot,cold,cold,hot] by rfl] at e
  simp only [fillTrace,Rail.fill,drop,Nat.add_zero] at e
  cases q : x n <;> rw [q] at e <;> exact e

theorem contact (h : Holds x n k) : steps x 5 n=(x n ^^ decide (0<k)) := by
  unfold Holds at h
  rw [←recover k]
  generalize bit k=b at *
  generalize k/2=i at *
  cases b with
  | false =>
    have q := Logic.output (i:=0) (k:=i) (by simpa using h : Running x n (0+i) false)
    simpa [number] using q
  | true =>
    rw [decide_eq_true (show 0<number i true by simp [number]),Bool.xor_true]
    cases i with
    | zero => exact high (digits "2200020") h.mark.future
    | succ i =>
      rw [Nat.add_comm] at h
      exact high (digits "2201220") h.pulses.split.1

end Signed

end Rule30.Grid.Revisit.Majority
