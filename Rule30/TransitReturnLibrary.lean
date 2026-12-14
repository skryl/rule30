import Rule30.TransitReturnCheck
import Rule30.TransitReturnPhysical

/-!
Turn every flat controller/register table of total width at most four
into a physical exterior. The same exterior and same 64-tick pass work
for all initial strip contents and all iteration counts.
-/
namespace Rule30.Controlled.Exact.Lift.Library
open Rotor.Front.Pair.Compass.Four (joinBit stripe sweep)
open Arithmetic Codes
open Transit (X steps path data)

abbrev Key := Fin 4096

set_option exponentiation.threshold 300000 in
private theorem blank (k : Key) (i : Nat) (hi : 73≤i) :
    dictionary.testBit (lanes*i+k.val) = false := by
  apply Nat.testBit_lt_two_pow
  have e := dictionary.small
  rw [Nat.one_shiftLeft] at e
  exact Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by unfold lanes;omega))

def program (k : Key) : X :=
  ⟨fun i => dictionary.testBit (lanes*i+k.val),73,blank k⟩

theorem short (k : Key) : Transit.Time.Short (program k) 73 := blank k

def Aligned (k : Key) (w : Nat) (z : X) :=
  ∀ i, z.val i = w.testBit (lanes*i+k.val)

variable {k : Key} {w : Nat} {x : X}

theorem Aligned.after (h : Aligned k w x) (t : Nat) :
    Aligned k (sweep lanes w t) (steps x t) := by
  induction t generalizing w x with
  | zero => exact h
  | succ t ih =>
    rw [sweep,← Transit.steps_next]
    apply ih
    intro i
    change (x.val i ^^ (x.val (i+1) || x.val (i+2))) = _
    rw [h,h,h]
    exact (Plan.Packed.update_bit (L:=lanes) (i:=i) (j:=k.val) w).symm

private theorem packed (k : Key) (x : Tape) (d b a c : Nat)
    (d0 : x 0 = d.testBit k.val) (d1 : x 1 = b.testBit k.val)
    (d2 : x 2 = a.testBit k.val) (d3 : x 3 = c.testBit k.val) :
    Aligned k (field d b a c) (data 4 x (program k)) := by
  intro i
  have lt : k.val<lanes := k.isLt
  unfold field
  match i with
  | 0 => rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt];exact d3
  | 1 => rw [joinBit.later,Nat.mul_zero,Nat.zero_add,joinBit.here lt];exact d2
  | 2 => rw [joinBit.later,joinBit.later,Nat.mul_zero,Nat.zero_add,joinBit.here lt];exact d1
  | 3 =>
    rw [joinBit.later,joinBit.later,joinBit.later,Nat.mul_zero,Nat.zero_add,joinBit.here lt]
    exact d0
  | i+4 =>
    rw [joinBit.later,joinBit.later,joinBit.later,joinBit.later]
    simp only [data,if_neg (show ¬i+4<4 by omega),Nat.add_sub_cancel];rfl

private theorem pick (k : Key) (v : Bool) : (plane v).testBit k.val=v := by
  have h : k.val<lanes := k.isLt
  cases v <;> simp [plane,h]

def operation (k : Key) := mask id k.val.testBit

theorem execute (k : Key) (x : Tape) :
    steps (data 4 x (program k)) 64 = data 4 (operation k x) (program k) := by
  have a : Aligned k (first (x 0) (x 1) (x 2) (x 3)) (data 4 x (program k)) :=
    packed _ _ _ _ _ _ (pick ..).symm (pick ..).symm (pick ..).symm (pick ..).symm
  have u := a.after 64
  rw [checked] at u
  have stripe_bit (j : Nat) := stripe.correct j 12 k.val k.isLt
  have bit1 : StripBits.number x 1 = (x 0).toNat := by
    cases e : x 0 <;> simp [StripBits.number,e]
  have bit2 : StripBits.number x 2 = 2*(x 1).toNat+(x 0).toNat := by
    rw [StripBits.number,bit1]
    cases x 1 <;> simp
  have r : Aligned k (last (x 0) (x 1) (x 2) (x 3)) (data 4 (operation k x) (program k)) := by
    apply packed <;>
      simp only [Nat.testBit_xor,Nat.testBit_and,pick,stripe_bit,operation,
        mask,id_eq,row,decode,table,plus,times,bit,bit1,bit2,shift]
    all_goals first | rfl | simp [offset,width,StripBits.number,bit1,bit2,← Nat.add_assoc]
  exact Subtype.ext (funext fun i => (u i).trans (r i).symm)

theorem returns (k : Key) : steps (program k) 64 = program k := by
  have h := execute k (fun _ => false)
  rw [Transit.steps_data] at h
  apply Subtype.ext
  funext i
  have e := congrArg (fun z : X => z.val (i+4)) h
  simpa only [data,if_neg (show ¬i+4<4 by omega),Nat.add_sub_cancel] using e

theorem correct (k : Key) :
    Same 4 (scan (path (program k) 64)) (operation k) := by
  intro x i lt
  have h := execute k x
  rw [Transit.steps_data] at h
  have e := congrArg (fun z : X => z.val (3-i)) h
  simpa only [data,if_pos (show 3-i<4 by omega),show 4-1-(3-i)=i by omega] using e

end Rule30.Controlled.Exact.Lift.Library
