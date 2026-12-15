import Rule30.WatchHeadCanalLaneGrowthClock

/-! Exact moves for every nonempty command. Once an unmarked
tape empties, the absorbing state is labelled every 18 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Compass.Pulse (Word)
open Fast (Clock)
open Latch (Scan.state)

def costAt (k : Nat) : Word → Nat
  | [] => 1
  | h::w => cost program (3*k) h w

def duration (a b : Bool) (k : Nat) := costAt k (current a b k).tape

def count (a b : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => count a b k + duration a b k

def time (a b : Bool) (k : Nat) := 18 * count a b k

variable (a b : Bool)

theorem positiveDuration (k : Nat) : 0<duration a b k := by
  unfold duration
  cases (current a b k).tape with
  | nil => exact Nat.zero_lt_one
  | cons h w => exact (Queue.crossed program (3*k) h w).1

theorem nextTime (k : Nat) : time a b (k+1)=time a b k+18*duration a b k := by
  rw [time,count,Nat.mul_add];rfl

theorem increasing {i j : Nat} (e : i<j) : time a b i<time a b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [nextTime]
    have h := positiveDuration a b j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with r|r
    · have := ih r;omega
    subst i;omega

theorem advance (k : Nat) : current a b (k+1)=CTS.next (current a b k) := by
  rw [current,Latch.Scan.add program]
  rfl

private theorem alive (k : Nat) (h : ¬CTS.halted (current a b (k+1))) :
    ¬CTS.halted (current a b k) := by
  intro e
  apply h
  rw [advance,CTS.next,show (current a b k).tape=[] from e]
  exact e

theorem indexed (k : Nat) (h : ¬CTS.halted (current a b k)) :
    (current a b k).phase=phase program (3*k) ∧
    Queue.launch 0 [a,b]+count a b k=Queue.launch (3*k) (current a b k).tape := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have g := alive a b k h
    obtain ⟨p,q⟩ := ih g
    generalize cEq : current a b k=c at g p q
    cases c with
    | mk r w =>
      change r=phase program (3*k) at p
      subst r
      cases w with
      | nil => exact False.elim (g rfl)
      | cons d w =>
        change Queue.launch 0 [a,b]+count a b k=Queue.launch (3*k) (d::w) at q
        have u : current a b k=Scan.state program (3*k) (d::w) := cEq
        rw [advance,u,Latch.Scan.advance,Nat.mul_succ]
        refine ⟨rfl,?_⟩
        rw [count,←Nat.add_assoc,q,duration,u]
        exact (Queue.crossed program (3*k) d w).2

variable (n : Nat)

theorem launchAt (k : Nat) (h : ¬CTS.halted (current a b k)) :
    let c := sender n a b
    c.State (current a b k) (count a b k) ∧
    c.parse (c.row (count a b k)) (3*k) (current a b k).tape=true ∧
    (c.RawMove (Fast.shape program) (c.row (count a b k)) (duration a b k)) ∧
    c.State (current a b (k+1)) (count a b (k+1)) := by
  intro c
  obtain ⟨p,q⟩ := indexed a b k h
  have e : c.E+count a b k=Queue.launch (3*k) (current a b k).tape := q
  have r : c.State (current a b k) (count a b k) := ⟨3*k,p,e⟩
  have v : c.RawMove (Fast.shape program) (c.row (count a b k)) (duration a b k) := by
    unfold duration
    cases t : (current a b k).tape with
    | nil => exact False.elim (h t)
    | cons d w =>
      rw [t] at e
      exact (c.rawMove (loaded n a b) e _).mpr rfl
  refine ⟨r,(c.parsed e ..).mpr ⟨rfl,rfl⟩,v,?_⟩
  rw [advance,count]
  exact ((c.rawTransition (loaded n a b) r).2 _ v).2

theorem forever (k : Nat) :
    let c := sender n a true
    (c.State (current a true k) (count a true k)) ∧
    c.RawMove (Fast.shape program) (c.row (count a true k)) (duration a true k) ∧
    ¬ c.Mark 7 3 (c.row (count a true k)) := by
  intro c
  have h := grows a k
  have u := launchAt a true n k h.1
  exact ⟨u.1,u.2.2.1,fun p => h.2 ((c.mark (p:=goal) u.1).mpr p)⟩

theorem runTo (k : Nat) :
    Age.Run program (sender n a true) 0 k (count a true k) := by
  have append {k : Nat} {x : Clock} {r s d : Nat} (g : Age.Run program x r k s)
      (u : Age.valid program x s d) : Age.Run program x r (k+1) (s+d) := by
    induction g with
    | ready => exact .step u (.ready _)
    | step h _ ih => exact .step h (ih u)
  induction k with
  | zero => exact .ready 0
  | succ k ih =>
    rw [count]
    exact append ih (.inr ⟨loaded n a true,(forever a n k).2.1⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
