import Rule30.TritProgram

/-!
A row containing many copies of the first trit instruction excludes early
hits even in its unknown past. A Rule 30 preimage of two adjacent copies
contains a whole copy in the preceding phase. The last 16 bits scanned
from the right suffice to remove the dependence on the exterior.
-/
namespace Rule30.Runway
open Packet Plan.Packed
open TritLatch (pulse pulse_bit)

private def back (a : Nat) (u v : Bool) : Nat → Nat
  | 0 => u.toNat+2*v.toNat
  | n+1 =>
    let z := back (a >>> 1) u v n
    2*z + (localRule (a.testBit 0) (z.testBit 0) (z.testBit 1)).toNat

variable {x : Row} {j : Int} {n m a d t k : Nat}

private theorem restore (h : Has (step x) (j+1) n a) :
    Has x j (n+2) (back a (x (j+n)) (x (j+n+1)) n) := by
  induction n generalizing j a with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero]
    intro i hi
    have eq (u v : Bool) : ∀ z : Fin 2,
        (back 0 u v 0).testBit z.val=(if z.val=0 then u else v) := by
      decide +revert +kernel
    match i with
    | 0 =>
      rw [back]
      exact (eq _ _ 0).trans (by simp)
    | 1 =>
      rw [back]
      exact (eq _ _ 1).trans (by simp)
    | _+2 => omega
  | succ n ih =>
    have tail : Has (step x) (j+1+1) n (a >>> 1) := by
      intro i hi
      rw [Nat.testBit_shiftRight,h _ (by omega)]
      congr 1
      omega
    have r := ih tail
    rw [show j+1+↑n=j+↑(n+1:Nat) by omega] at r
    intro i hi
    have e (z : Nat) (b : Bool) (i : Nat) :
        (2*z+b.toNat).testBit (i+1)=z.testBit i := by
      rw [Nat.testBit_succ,show (2*z+b.toNat)/2=z by cases b <;> simp <;> omega]
    have f (z : Nat) (b : Bool) : (2*z+b.toNat).testBit 0=b := by
      cases b <;> simp [Nat.testBit_zero] <;> omega
    cases i with
    | zero =>
      have q := h 0 (by omega)
      rw [back,f,q,r 0 (by omega),r 1 (by omega),step]
      simp [localRule,Bool.xor_assoc]
    | succ i =>
      rw [back,e,r i (by omega)]
      congr 1
      omega

def phase (r : Nat) := evolve (trit.prepend 0 (trit.command 0)) (r%12)
def adjacent (r : Nat) := join 1 326 (phase r) (phase r)

private def detects (a : Nat) :=
  let v := (a >>> 2) &&& (a >>> 4) &&& (a >>> 6) &&& (a >>> 7)
  let u := a ||| (a >>> 1) ||| (a >>> 3) ||| (a >>> 5)
  v &&& ones 326 &&& (u ^^^ ones 326)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem synchronized : ∀ r : Fin 12, ∀ u v : Bool,
    agree 326 (back (adjacent (r.val+1)) u v 342) (phase r.val)=true := by
  decide +kernel

private theorem quiet : ∀ r : Fin 12, detects (adjacent r.val)=0 := by
  decide +kernel

theorem previous (r : Fin 12)
    (h : Has (step x) (j+1) 652 (adjacent (r.val+1))) : Has x j 326 (phase r.val) :=
  (restore (n:=342) (a:=adjacent (r.val+1)) (fun i hi => h i (by omega))).replace
    (by decide) (synchronized _ _ _)

private theorem occupied (hi : k<326) (m : ∀ i<8, a.testBit (k+i)=(0xd4:Nat).testBit i) :
    (detects a).testBit k=true := by
  have fst : a.testBit k=false := m 0 (by decide)
  simp only [detects,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,ones_bit,decide_eq_true hi,fst,
    Nat.add_comm 1 k,Nat.add_comm 2 k,Nat.add_comm 3 k,Nat.add_comm 4 k,
    Nat.add_comm 5 k,Nat.add_comm 6 k,Nat.add_comm 7 k,
    m 1 (by decide),m 2 (by decide),m 3 (by decide),m 4 (by decide),
    m 5 (by decide),m 6 (by decide),m 7 (by decide)]
  rfl

theorem forbidden (r : Fin 12) (h : Has x j 652 (adjacent r.val))
    (hk : k<326) (atSite : j+(k:Int)= -6) : ¬pulse.fires x := by
  intro f
  have m := occupied (a:=adjacent r.val) hk (by
    intro i hi
    rw [h _ (by omega),pulse_bit f i hi]
    congr 1
    omega)
  rw [quiet r] at m
  simp at m

end Rule30.Runway
