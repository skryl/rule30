import Rule30.DoubleTapeCascadeGate

/-! Every stage consumes the raw borrow emitted by its predecessor.
There is no limit on the number of digits. Each pair of physical
data cells is sampled once before its local operation and once
eight ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def value : List Digit → Nat
  | [] => 0
  | d::ds => d.val+4*value ds

def digits (n : Nat) : Nat → List Digit
  | 0 => []
  | k+1 => ⟨n%4,Nat.mod_lt n (by decide)⟩::digits (n/4) k

theorem digits.length (n k : Nat) : (digits n k).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [digits,List.length_cons,ih]

theorem digits.valueOf (n k : Nat) (small : n<4^k) : value (digits n k)=n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero] at small
    rw [digits,value]
    omega
  | succ k ih =>
    rw [digits,value,ih]
    · exact Nat.mod_add_div n 4
    rw [Nat.pow_succ] at small
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr small

theorem value.lt (ds : List Digit) : value ds<4^ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    omega

def Train (x : Row) (j : Int) : List Digit → Prop
  | [] => True
  | d::ds => Stage x (j-16) d ∧ Train (frame x 8) (j-16) ds

def opening (x : Row) (j : Int) : Nat → Nat
  | 0 => 0
  | k+1 => digit x (j-16)+4*opening (frame x 8) (j-16) k

def closing (x : Row) (j : Int) : Nat → Nat
  | 0 => 0
  | k+1 => digit (frame x 8) (j-16)+4*closing (frame x 8) (j-16) k

def last (x : Row) (j : Int) (k : Nat) := frame x (8*k) (j-16*k)

variable {x : Row} {j : Int} {ds : List Digit}

theorem last.succ (x : Row) (j : Int) (k : Nat) :
    last x j (k+1)=last (frame x 8) (j-16) k := by
  rw [last,last,show 8*(k+1)=8+8*k by omega,add,
    show j-16*↑(k+1:Nat)=j-16-16*k by omega]

theorem Train.correct (t : Train x j ds) :
    opening x j ds.length=value ds ∧
    last x j ds.length=(x j && decide (value ds=0)) ∧
    closing x j ds.length+(x j).toNat=value ds+4^ds.length*(last x j ds.length).toNat := by
  induction ds generalizing x j with
  | nil => simp [opening,value,last,closing,Ruler.origin]
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := t
    obtain ⟨a,b,c⟩ := ih tail
    have command := head.run.2.1
    rw [Int.sub_add_cancel] at command
    have e := head.balance
    rw [Int.sub_add_cancel] at e
    rw [List.length_cons,opening,closing,last.succ,value,head.open.1,a]
    refine ⟨rfl,?_,?_⟩
    · rw [b,command,borrow,Bool.and_assoc]
      have eq : (decide (d.val=0) && decide (value ds=0))=decide (d.val+4*value ds=0) := by
        rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
          decide_eq_true_eq]
        omega
      rw [eq]
    rw [Nat.pow_succ,Nat.mul_comm (4^ds.length) 4,Nat.mul_assoc 4]
    omega

theorem Train.zero (t : Train x j ds) (on : x j=true) :
    last x j ds.length=decide (value ds=0) := by
  rw [t.correct.2.1,on,Bool.true_and]

theorem Train.hold (t : Train x j ds) (off : x j=false) :
    closing x j ds.length=value ds := by
  have e := t.correct.2.2
  rw [t.correct.2.1,off] at e
  simpa using e

theorem Train.decrement (t : Train x j ds) (on : x j=true) (pos : 0<value ds) :
    closing x j ds.length+1=value ds := by
  have e := t.correct.2.2
  rw [t.zero on,decide_eq_false (by omega : value ds≠0),on] at e
  simpa using e

theorem Train.wrap (t : Train x j ds) (on : x j=true) (zero : value ds=0) :
    closing x j ds.length+1=4^ds.length := by
  have e := t.correct.2.2
  rw [t.zero on,zero,on] at e
  simpa using e

/-- With complemented digit encoding the same hardware increments.
The terminal raw borrow is then the overflow flag. -/
def mirrored (n k : Nat) := 4^k-1-n

theorem Train.increment (t : Train x j ds) (on : x j=true) (room : 0<value ds) :
    mirrored (closing x j ds.length) ds.length=mirrored (value ds) ds.length+1 := by
  have bound := value.lt ds
  have next := t.decrement on room
  unfold mirrored
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
