import Rule30.WatchHeadCanalSproutClock

/-! Exact moves for every nonempty command. Once an unmarked
tape empties, the absorbing state is labelled every 2 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Compass.Pulse (Word)
open Fast (Clock)
open Latch (Scan.state)

def costAt (k : Nat) : Word → Nat
  | [] => 1
  | h::w => cost prog (3*k) h w

def duration (a b z : Bool) (k : Nat) := costAt k (current a b z k).tape

def count (a b z : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => count a b z k + duration a b z k

def time (a b z : Bool) (k : Nat) := 2 * count a b z k

variable (a b z : Bool)

theorem positiveDuration (k : Nat) : 0<duration a b z k := by
  unfold duration
  cases (current a b z k).tape with
  | nil => exact Nat.zero_lt_one
  | cons h w => exact (Queue.crossed prog (3*k) h w).1

theorem nextTime (k : Nat) : time a b z (k+1)=time a b z k+2*duration a b z k := by
  rw [time,count,Nat.mul_add];rfl

theorem increasing {i j : Nat} (e : i<j) : time a b z i<time a b z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [nextTime]
    have h := positiveDuration a b z j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with r|r
    · have := ih r;omega
    subst i;omega

theorem advance (k : Nat) : current a b z (k+1)=CTS.next (current a b z k) := by
  rw [current,Latch.Scan.add prog]
  rfl

private theorem alive (k : Nat) (h : ¬CTS.halted (current a b z (k+1))) :
    ¬CTS.halted (current a b z k) := by
  intro e
  apply h
  rw [advance,CTS.next,show (current a b z k).tape=[] from e]
  exact e

theorem indexed (k : Nat) (h : ¬CTS.halted (current a b z k)) :
    (current a b z k).phase=phase prog (3*k) ∧
    Queue.launch 0 [a,b,z]+count a b z k=Queue.launch (3*k) (current a b z k).tape := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have g := alive a b z k h
    obtain ⟨p,q⟩ := ih g
    generalize cEq : current a b z k=c at g p q
    cases c with
    | mk r w =>
      change r=phase prog (3*k) at p
      subst r
      cases w with
      | nil => exact False.elim (g rfl)
      | cons d w =>
        change Queue.launch 0 [a,b,z]+count a b z k=Queue.launch (3*k) (d::w) at q
        have u : current a b z k=Scan.state prog (3*k) (d::w) := cEq
        rw [advance,u,Latch.Scan.advance,Nat.mul_succ]
        refine ⟨rfl,?_⟩
        rw [count,←Nat.add_assoc,q,duration,u]
        exact (Queue.crossed prog (3*k) d w).2

variable (n : Nat)

theorem launchAt (k : Nat) (h : ¬CTS.halted (current a b z k)) :
    let c := sender n a b z
    c.State (current a b z k) (count a b z k) ∧
    c.parse (c.row (count a b z k)) (3*k) (current a b z k).tape=true ∧
    (c.RawMove (Fast.shape prog) (c.row (count a b z k)) (duration a b z k)) ∧
    c.State (current a b z (k+1)) (count a b z (k+1)) := by
  intro c
  obtain ⟨p,q⟩ := indexed a b z k h
  have e : c.E+count a b z k=Queue.launch (3*k) (current a b z k).tape := q
  have r : c.State (current a b z k) (count a b z k) := ⟨3*k,p,e⟩
  have v : c.RawMove (Fast.shape prog) (c.row (count a b z k)) (duration a b z k) := by
    unfold duration
    cases t : (current a b z k).tape with
    | nil => exact False.elim (h t)
    | cons d w =>
      rw [t] at e
      exact (c.rawMove (loaded n a b z) e _).mpr rfl
  refine ⟨r,(c.parsed e ..).mpr ⟨rfl,rfl⟩,v,?_⟩
  rw [advance,count]
  exact ((c.rawTransition (loaded n a b z) r).2 _ v).2

theorem forever (k : Nat) :
    let c := sender n a false true
    (c.State (current a false true k) (count a false true k)) ∧
    c.RawMove (Fast.shape prog) (c.row (count a false true k)) (duration a false true k) ∧
    ¬ c.Mark 4 3 (c.row (count a false true k)) := by
  intro c
  have h := grows a k
  have u := launchAt a false true n k h.1
  exact ⟨u.1,u.2.2.1,fun p => h.2 ((c.mark (p:=goal) u.1).mpr p)⟩

theorem runTo (k : Nat) :
    Age.Run prog (sender n a false true) 0 k (count a false true k) := by
  have append {k : Nat} {x : Clock} {r s d : Nat} (g : Age.Run prog x r k s)
      (u : Age.valid prog x s d) : Age.Run prog x r (k+1) (s+d) := by
    induction g with
    | ready => exact .step u (.ready _)
    | step h _ ih => exact .step h (ih u)
  induction k with
  | zero => exact .ready 0
  | succ k ih =>
    rw [count]
    exact append ih (.inr ⟨loaded n a false true,(forever a n k).2.1⟩)

theorem dates :
    count a b z 1=first a ∧ count a b z 2=first a+second b := by
  cases a <;> cases b <;> cases z <;> decide +kernel

theorem activeTimes :
    time a true false 1=writer a ∧ time a true false 2=fresh a ∧
    count a true false 3=hit a ∧ time a true false 3=trigger a := by
  cases a <;> decide +kernel

theorem growthTime :
    time a false true 3=(if a then 14180208818 else 14180208822) := by
  cases a <;> decide +kernel

theorem arrival :
    let x := sender n a true false
    x.E+hit a=Queue.launch 9 [true] ∧
    x.Mark 4 3 (x.row (hit a)) ∧
    x.RawMove (Fast.shape prog) (x.row (hit a)) (duration a true false 3) := by
  intro x
  have h := (generation a).2.2
  have u : ¬CTS.halted (current a true false 3) := by
    rw [CTS.halted,h.1]
    decide
  have q := launchAt a true false n 3 u
  rw [(activeTimes a).2.2.1] at q
  refine ⟨?_,(x.mark (p:=goal) q.1).mp h.2.1,q.2.2.1⟩
  have e := (indexed a true false 3 u).2
  rw [(activeTimes a).2.2.1,h.1] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
