import Rule30.OneStart

/-!
Each word below is consumed once, from left to right. The latch
stays high through the first one. A fixed microprogram either
counts a constant number of units per cell or takes just one unit
while the latch is high. No transition needs the word length.
-/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (body)
open Plan (Target)
open Pulse (Word)

inductive Rate
  | all (k : Nat)
  | lead

def Rate.units : Rate → Bool → Nat
  | .all k, _ => k
  | .lead, q => q.toNat

def scan (r : Rate) (f : Meter → Meter) : Bool → Word → Meter → Meter
  | _, [], z => z
  | q, b::w, z => scan r f (q && !b) w (repeatOp f (r.units q) z)

def runLength : Word → Nat
  | [] => 0
  | b::w => if b then 1 else runLength w+1

theorem all (f : Meter → Meter) (k : Nat) (q : Bool) (w : Word) (z : Meter) :
    scan (.all k) f q w z=repeatOp f (k*w.length) z := by
  induction w generalizing q z with
  | nil => simp [scan,repeatOp]
  | cons b w ih =>
    rw [scan,ih,List.length_cons,Nat.mul_succ,Nat.add_comm,repeat_add]
    rfl

theorem inactive (f : Meter → Meter) (w : Word) (z : Meter) :
    scan .lead f false w z=z := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem lead (f : Meter → Meter) (w : Word) (z : Meter) :
    scan .lead f true w z=repeatOp f (runLength w) z := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp [scan,inactive,runLength,Rate.units]
    | false =>
      rw [scan,runLength,if_neg (by decide),Nat.add_comm,repeat_add]
      exact ih _

def readGap (skip : Bool) (d : Nat) (x y : Word) : Meter :=
  let a := scan .lead (take 0) true x (.up d)
  if a.spilled && skip then a
  else
    let b := scan .lead (give 1) true y (.up a.amount)
    if a.spilled then .down b.amount else b

def readWidth (r k d : Nat) (x y : Word) : Meter :=
  let a := scan (.all k) (take r) true x (.up d)
  if a.spilled then .down (scan (.all k) (give r) true y a).amount
  else scan (.all k) (give 1) true y a

theorem gap_twice (b : Bool) (d : Nat) (v : Word) :
    readGap b d v v=check b d (runLength v) := by simp only [readGap,check,lead]

theorem width_twice (r k d : Nat) (v : Word) :
    readWidth r k d v v=scale r d (k*v.length) := by simp only [readWidth,scale,all]

def serial {p : Target} (f : Bool) (x y : Word) (s : State p) : State p :=
  match s.mode with
  | .read a b i =>
    if f then
      let r := inc i
      upon a b r (readGap (skip (record a b r)) s.count x y)
    else s
  | .grow a => result a (readWidth (radix p) (2*body a.prod) s.count x y)
  | .wait a => arrive a (if f then readGap false s.count x y else .up s.count)
  | _ => s

theorem twice {p : Target} (f : Bool) (v : Word) (s : State p) :
    serial f v v s=applyOne f (if f then runLength v else 0) v.length s := by
  obtain ⟨m,d⟩ := s
  cases m <;> cases f <;> simp [serial,applyOne,gap_twice,width_twice,test]

end Rule30.One
