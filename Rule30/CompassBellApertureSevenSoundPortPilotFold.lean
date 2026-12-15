import Rule30.WatchHeadCanalScan

/-! Prepare the address and elapsed age of a generation cut using
composed folds on the input. Each expansion keeps one address,
passing individual rule bits to the next fold. The final tape is
not an input to the calibration or consulted for emptiness. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open Latch.Scan (span)
open CTS (Program)

/-- The type of a left fold, polymorphic in the accumulator. -/
abbrev Feeder := (A : Type) → (A → Bool → A) → A → A

def read (w : Word) : Feeder := fun _ step s => w.foldl step s
def count (f : Feeder) := f Nat (fun n _ => n+1) 0

def relay (p : Program) (A : Type) (step : A → Bool → A) (s : Nat × A) (b : Bool) :=
  (s.1+3,(production p s.1 b).foldl step s.2)

def expandAt (p : Program) (j : Nat) (f : Feeder) : Feeder := fun A step s =>
  (f (Nat × A) (relay p A step) (j,s)).2

structure Meter where
  address : Nat
  endAt : Nat
  ticks : Nat

def add (p : Program) (s : Meter) (b : Bool) : Meter :=
  let v := production p s.address b
  ⟨s.address+3,s.endAt+3*v.length,s.ticks+(skip s.address b+2^s.endAt*body v)⟩

structure Job where
  index : Nat
  age : Nat
  feed : Feeder

def next (p : Program) (q : Job) : Job :=
  let k := q.index+count q.feed
  let j := 3*q.index
  let m := q.feed Meter (add p) ⟨j,3*k,q.age⟩
  ⟨k,m.ticks,expandAt p j q.feed⟩

def plan (p : Program) (w : Word) : Nat → Job
  | 0 => ⟨0,0,read w⟩
  | k+1 => next p (plan p w k)

theorem length (w : Word) : count (read w)=w.length := by
  have h (n : Nat) : w.foldl (fun r _ => r+1) n=n+w.length := by
    induction w generalizing n with
    | nil => simp
    | cons b w ih => rw [List.foldl_cons,ih,List.length_cons];omega
  exact (h 0).trans (Nat.zero_add _)

theorem transfer (p : Program) (w : Word) (j : Nat) :
    expandAt p j (read w)=read (Latch.Scan.emitted p j w) := by
  funext A step s
  change (w.foldl (relay p A step) (j,s)).2=(Latch.Scan.emitted p j w).foldl step s
  induction w generalizing j s with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons,relay,Latch.Scan.emitted,List.foldl_append]
    exact ih _ _

theorem measured (p : Program) (w : Word) (j d t : Nat) :
    (read w Meter (add p) ⟨j,d,t⟩).ticks=t+span p j d w := by
  unfold read
  induction w generalizing j d t with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons,add]
    dsimp only
    rw [ih,span,Nat.add_assoc]

theorem extension (p : Program) (w : Word) (k u : Nat) :
    next p ⟨k,u,read w⟩=
      ⟨k+w.length,u+span p (3*k) (limit (3*k) w) w,read (Latch.Scan.emitted p (3*k) w)⟩ := by
  simp only [next,length,measured,transfer,limit,Nat.mul_add]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
