import Rule30.DoubleRelayFoldLoop

/-!
Decode the unary fields from the current opening suffix. The fifth
digit distinguishes the two transfer directions. The fourth digit
of the last Y record gives the low bit of the upper value.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape flow low)

structure Marks where
  y : Nat
  x : Nat
  size : Nat
  bit : Bool
  deriving DecidableEq, Repr

namespace Marks

def debit (n : Nat) (b : Bool) (k : Nat) : Marks := ⟨n+1,0,k,b⟩
def credit (r k : Nat) : Marks := ⟨0,r,k,false⟩

def prepend (d e : OutPort.Digit) (s : Marks) : Marks :=
  if e=2 then
    if s.y=0 then credit (s.x+1) s.size else credit 1 (sum (s.y-1) s.bit)
  else
    if s.y=0 then debit 0 (decide (d=2)) s.x else debit s.y s.bit s.size

def code (s : Marks) : Part :=
  if s.y=0 then
    if s.x=0 then .finish else .credit (s.x-1) (s.size-s.x)
  else .debit (s.size-(s.y-1)) (s.y-1) s.bit

end Marks

def marks : Tape → Marks
  | _::_::_::d::e::ds => (marks ds).prepend d e
  | _ => Marks.credit 0 0

variable {n a r k i : Nat} {b q : Bool} {ds : Tape}

theorem sliceMarks (h : marks ds=Marks.credit a a) (n : Nat) (b : Bool) :
    marks (slice n b ds)=Marks.debit n b a := by
  induction n with
  | zero =>
    change marks (0::0::0::(if b then 2 else 0)::0::ds)=_
    rw [marks,h];cases b <;> rfl
  | succ n ih =>
    change marks (0::0::0::0::0::slice n b ds)=_
    rw [marks,ih];rfl

theorem push (h : marks ds=Marks.debit n b a) (r : Nat) :
    marks (copies back (r+1) ds)=Marks.credit (r+1) (sum n b) := by
  induction r with
  | zero =>
    change marks (0::0::0::2::2::ds)=_
    rw [marks,h];rfl
  | succ r ih =>
    change marks (0::0::0::2::2::copies back (r+1) ds)=_
    rw [marks,ih];rfl

theorem levelMarks (a : Nat) : marks (levels a)=Marks.credit a a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    cases a with
    | zero => rw [zero];rfl
    | succ a =>
      rw [positive _ (by omega),front,push (sliceMarks (ih _ (by omega)) _ _),Part.half]

theorem frontMarks (k : Nat) : marks (front k)=Marks.debit (k/2) (low k) (k/2) :=
  sliceMarks (levelMarks _) _ _

theorem creditMarks (r k : Nat) :
    marks (copies back (r+1) (front k))=Marks.credit (r+1) k := by
  rw [push (frontMarks _),Part.half]

theorem full (a n : Nat) (b : Bool) :
    marks (bank a n b)=Marks.debit n b (a+n) := sliceMarks (levelMarks _) _ _

theorem recover (j : Part) : (marks j.tape).code=j := by
  cases j with
  | debit a n b =>
    rw [Part.tape,sliceMarks (levelMarks _)]
    simp [Marks.code,Marks.debit]
  | credit r h =>
    rw [Part.tape,creditMarks]
    simp [Marks.code,Marks.credit];omega
  | finish => rfl

end Rule30.Two.Feedback.Five.Watch.Fold
