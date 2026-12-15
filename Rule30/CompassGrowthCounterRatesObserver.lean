import Rule30.CompassGrowthCounterRatesCursor

/-!
The physical observer reads a raw bit and its one-tick successor.
Its three positions suffice for the label and both register amounts.
Every tick of the trajectory is silent under the same detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
open Stop (detector)

def VisitAt (n : Nat) (s : Task) (y : Row) : Prop :=
  ∃ z t, Armed z n ∧ t%11=phase s.fast ∧ y=run z t

def follow (n : Nat) (p : Cursor × Row) :=
  let a := p.1.sample n p.2 (step p.2)
  (a.2,run p.2 a.1)

def clock (n : Nat) (s : Task) : Nat → Nat
  | 0 => 0
  | i+1 => clock n s i+lag n (iterateSource Task.onward s i)

variable {n : Nat} {s : Task} {y : Row}

namespace VisitAt
variable (h : VisitAt n s y)
include h

theorem quiet : ¬detector.eventually y := by
  obtain ⟨z,t,a,_,rfl⟩ := h
  rintro ⟨u,e⟩
  exact a.quiet ⟨t+u,by rw [run_add];exact e⟩

theorem scans (d : Nat) :
    let j := probe n d
    PinsAt y s.fast j ∧ test y s.fast j=decide (d=0) ∧
      write y s.fast j=if d=0 then !s.fast else s.fast := by
  obtain ⟨z,t,a,g,rfl⟩ := h
  exact a.scan g d

theorem decided :
    let c := cursor n s
    test y c.fast c.active=decide (s.sender=0 ∧ s.pay=.test) ∧
      step y (out c.fast c.active)=s.onward.fast := by
  obtain ⟨_,a,b⟩ := h.scans s.remaining
  simp only [s.done] at a
  refine ⟨a,?_⟩
  change write y s.fast (probe n s.remaining)=_
  rw [b,Task.onward]
  split
  · rfl
  rw [Task.ordinary];split <;> rfl

theorem response :
    (cursor n s).sample n y (step y)=(lag n s,cursor n s.onward) := by
  obtain ⟨_,a,b⟩ := h.scans s.remaining
  rw [Cursor.sample]
  dsimp only [cursor]
  rw [a,show step y (out s.fast (probe n s.remaining))=_ from b,lag,Task.onward]
  by_cases g : s.remaining=0
  · rw [if_pos (decide_eq_true g),if_pos g,if_pos g,if_pos g]
    exact congrArg (Prod.mk _) (turned n s _)
  rw [if_neg (by simpa using g : ¬decide (s.remaining=0)=true),
    if_neg g,if_neg g,if_neg g]
  exact congrArg (Prod.mk _) (advanced n s g)

theorem next : VisitAt n s.onward (run y (lag n s)) := by
  obtain ⟨z,t,a,l,rfl⟩ := h
  exact ⟨z,t+lag n s,a,alignment n s l,(run_add _ _ _).symm⟩

theorem stream (i : Nat) :
    let u := iterateSource Task.onward s i
    let r := run y (clock n s i)
    VisitAt n u r ∧ iterateSource (follow n) (cursor n s,y) i=(cursor n u,r) ∧
      u.report=iterateSource (Two.step table) s.report i := by
  induction i with
  | zero => exact ⟨h,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b,d⟩ := ih
    dsimp only
    rw [Stop.successor,Stop.successor,Stop.successor,clock,run_add,b,follow]
    dsimp only
    rw [a.response,←d,Task.step]
    exact ⟨a.next,rfl,rfl⟩

end VisitAt

theorem clock_lower (n : Nat) (s : Task) (i : Nat) : i≤clock n s i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [clock]
    have := progress n (iterateSource Task.onward s i)
    omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
