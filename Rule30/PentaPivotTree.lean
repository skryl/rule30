import Rule30.PentaPivotKey

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}

def flag (b : Bool) (s : Digit) := s==4 || s==(if b then 3 else 0)

def action (b : Bool) (s : Digit) : Digit :=
  (if b then [1,4,0,2,3] else [2,0,1,4,3])[s.val]!

def changed (b : Bool) (s : Digit) : Digit :=
  (if b then [2,3,2,0,0] else [0,2,2,3,0])[s.val]!

def target (b : Bool) (s : Digit) (e : Bool) := if e then changed b s else action b s

theorem effective (b : Bool) (s : Digit) : action b s≠changed b s := by decide +revert +kernel

theorem injective (b : Bool) (s t : Digit) : action b s=action b t → s=t := by
  decide +revert +kernel

def west (y : Row) : Row := fun i => short y (i-2)
def deck (b : Bool) (y : Row) := (Dense.cmd (Five.code b)).load (west y)

def first (b : Bool) (a : Nat) := join 1 19 (Five.code b) a
def born (b : Bool) (a : Nat) := evolve (first b a) 13

inductive Proof where
  | branch (zero one : Proof)
  | pass (width : Nat) (path : String) (more : Dense.Steps)

def check (b c : Bool) (s : Digit) : Proof → Nat → Nat → Bool
  | .branch l r,m,a =>
    check b c s l (m+1) (join 1 m a 0) && check b c s r (m+1) (join 1 m a 1)
  | .pass n p ps,m,a =>
    decide (elapsed (Stride.parse p)=13) && decide (3≤n) &&
    checkSteps (born b a) n (19+m) (first b a) (Stride.parse p) &&
    Five.check s (codes c) ps (n-3) (born b a >>> 3)

def pivot (x : Row) (c : Bool) : Row := Splice.set x c

theorem leaf (h : LeftEq x (deck b y)) (ha : Has x 0 m a)
    (base : LeftEq (pivot x c) (bundle c y))
    {p : String} {ps : Dense.Steps}
    (ok : check b c s (.pass n p ps) m a=true) :
    Held (Recurrent.frame (pivot x c) 3) y s := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨time,_⟩,steps⟩,result⟩ := ok
  obtain ⟨k,_⟩ := readied (Dense.shielded (q:=Five.code b)
    ((show ∀u : Bool,Dense.safe (Five.code u)=true by decide +kernel) b)) h
  have t : Has x (-19) 19 (Five.code b) := k
  have f := Stride.sound (t.append ha) steps
  rw [time] at f
  have t1 : Has (pivot x c) 0 (n-3) (born b a >>> 3) := by
    intro i l
    rw [pivot,Splice.set,if_neg (by omega),Splice.entry,Nat.testBit_shiftRight,
      f (3+i) (by omega),Recurrent.frame]
    congr 1 <;> omega
  exact Five.run_all (qs:=codes c) (ps:=ps) (guarded c) base t1 result

theorem sound (h : LeftEq x (deck b y)) (ha : Has x 0 m a)
    (base : LeftEq (pivot x c) (bundle c y))
    {p : Proof} (ok : check b c s p m a=true) :
    Held (Recurrent.frame (pivot x c) 3) y s := by
  induction p generalizing m a with
  | pass => exact leaf h ha base ok
  | branch l r il ir =>
    rw [check,Bool.and_eq_true] at ok
    have t : Has x (0+m) 1 (x (0+m)).toNat := by
      intro i l
      rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
      cases x (0+m) <;> decide
    cases e : x (0+m) <;> rw [e] at t
    · exact il (ha.append t) ok.1
    exact ir (ha.append t) ok.2

end Rule30.Penta.Pivot
