import Rule30.TwoRenewBinaryScan

/-!
A literal low bit and a high word suffice, even for a zero input.
A fixed zero at the end captures a true positive carry. A single
packet bit distinguishes a negative wrap from its natural value.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control

def digit (n : Nat) := decide (n%2=1)
def bits : Nat → Nat → Word
  | _,0 => []
  | n,k+1 => digit n::bits (n/2) k

theorem length_bits (n k : Nat) : (bits n k).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [bits,List.length_cons,ih]

theorem split (n : Nat) : (digit n).toNat+2*(n/2)=n := by
  unfold digit
  by_cases h : n%2=1 <;> simp [h] <;> omega

theorem number_bits {n k : Nat} (h : n<2^k) : number (bits n k)=n := by
  induction k generalizing n with
  | zero => simp [bits,number] at *;omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [bits,number,ih (by omega),split]

def finish (w : Word) (m : Mode) :=
  if number w=0 then advance false m else .done

theorem high_finish (w : Word) (m : Mode) : last (w++[false]) m=finish w m := by
  induction w generalizing m with
  | nil => rfl
  | cons d w ih =>
    rw [List.cons_append,last,ih,finish,finish,number]
    cases d <;> cases m <;> by_cases h : number w=0 <;> simp [advance,h] <;>
      rw [if_neg (by omega)]

def amount (d : Bool) (w : Word) := d.toNat+2*number w
def result (n : Nat) (c : Bool) := if c then n-1 else n+1

def outcome (d : Bool) (w : Word) (c : Bool) := finish w (initial c d)
def issue (d : Bool) (w : Word) := (gate true d).seq (serial (w++[false]))

def exit (x : Row) (k : Nat) := frame (frame x 3) (7*(k+1))
def before (x : Row) (k : Nat) := (x (-1)).toNat+2*opened (frame x 3) k.succ
def digits (x : Row) (k : Nat) := (run x 4 3).toNat+2*closed (frame x 3) k.succ
def value (x : Row) (k : Nat) := if exit x k 2 then 0 else digits x k
def zero (x : Row) (k : Nat) := !exit x k 7

theorem duration (d : Bool) (w : Word) : (issue d w).cost=3+7*(w.length+1) := by
  rw [issue,Device.cost_seq,cost,List.length_append]
  rfl

theorem action (d : Bool) (w : Word) (c : Bool) :
    (issue d w).action (sign c)=label (outcome d w c) := by
  rw [issue,Device.apply_seq,low_step,act,high_finish]
  rfl

theorem decide_zero (d : Bool) (w : Word) (c : Bool) :
    (!(packet (label (outcome d w c))).testBit 7)=decide (result (amount d w) c=0) ∧
    (packet (label (outcome d w c))).testBit 2=(c && decide (amount d w=0)) ∧
    relay.action (label (outcome d w c))=sign (decide (result (amount d w) c=0)) := by
  unfold outcome finish amount result
  by_cases h : number w=0
  · rw [if_pos h,h]
    cases c <;> cases d <;> decide
  rw [if_neg h]
  have p : 1<d.toNat+2*number w := by omega
  have e : (if c then d.toNat+2*number w-1 else d.toNat+2*number w+1)≠0 := by
    cases c <;> simp <;> omega
  rw [decide_eq_false e,decide_eq_false (show d.toNat+2*number w≠0 by omega)]
  cases c <;> decide

def Active (x y : Row) (d : Bool) (w : Word) (c : Bool) :=
  (issue d w).Live x y (sign c)

variable {x y : Row} {w : Word} {d c : Bool}

theorem Active.start (h : Active x y d w c) :
    (gate true d).Live x (Dense.load (serial (w++[false])).tape y) (sign c) :=
  (Device.Live.split (d:=gate true d) (e:=serial (w++[false])) h).1

theorem Active.scan (h : Active x y d w c) :
    Scan (frame x 3) y (w++[false]) (initial c d) := by
  have r := (Device.Live.split (d:=gate true d) (e:=serial (w++[false])) h).2
  rw [low_step] at r
  exact r

theorem Active.sent (h : Active x y d w c) :
    Held (exit x w.length) y (label (outcome d w c)) := by
  have r := h.scan.resume
  rw [high_finish,List.length_append] at r
  exact r

theorem Active.probe (h : Active x y d w c) :
    zero x w.length=decide (result (amount d w) c=0) ∧
    exit x w.length 2=(c && decide (amount d w=0)) := by
  obtain ⟨p,t,_⟩ := decide_zero d w c
  rw [zero,←p,←t]
  exact ⟨congrArg Bool.not (h.sent.data 7 (by decide)).symm,(h.sent.data 2 (by decide)).symm⟩

end Rule30.Two.Renewal.Binary
