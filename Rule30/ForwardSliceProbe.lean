import Rule30.ForwardSliceQueue

/-!
Search for the first unequal pair at phases differing by 2^h
strobes. Its depth does not depend on the starting phase, and its
first member is the requested physical tap. The scanner never
calculates tap coordinates or calibration signs.
-/
namespace Rule30.ForwardSlice
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (code panel data stop launch skip)
open Pulse (Word)
open CTS (Program)

abbrev Source := Nat → Lane

def genuine (p : Program) (w : Word) (f : Source) :=
  ∀ k t, f k t=frame ((code p).row w) t (stop p-k)

def compare (f : Source) (P u h k : Nat) :=
  f k (P*u) != f k (P*(u+2^h))

def combine (a b : Bool) : Option Bool :=
  if a then (if b then none else some false) else some true

def first (e j : Nat) := e+2^j
def second (e j : Nat) := e+2^j+2^(j+1)

def fetch (f : Source) (P e j i k : Nat) :=
  combine (f i (P*first e j)) (f k (P*second e j))

/-- Depth is a proof coordinate. It is absent from the scanner. -/
def depth (p : Program) (j : Nat) := (stop p-(panel p).tap j).toNat

theorem routed (p : Program) (w : Word) :
    genuine p w (visit (route ((code p).row w) (stop p))) :=
  direct (padded p w)

theorem static (p : Program) (w : Word) :
    genuine p w (read (origin p (column ((code p).row w) 0))) := by
  intro k t
  exact congrFun (exact (padded p w) (initialized p w) k) t

theorem upright (p : Program) (w : Word) :
    genuine p w (read (still (column ((code p).row w) (stop p)))) := by
  intro k t
  exact congrFun (exact (padded p w) (stationary _ _) k) t

theorem boundary (p : Program) (j : Nat) :
    edge p<depth p j ∧ stop p-↑(depth p j)=(panel p).tap j := by
  have a := ForwardQueue.clearance p j
  unfold depth
  rw [terminal]
  omega

theorem farther (p : Program) {i j : Nat} (h : i<j) : depth p i<depth p j := by
  have a := (panel p).decreasing h
  have b := (boundary p i).2
  have c := (boundary p j).2
  omega

variable {p : Program} {w : Word} {f : Source}

theorem genuine.phase (g : genuine p w f) (k u : Nat) :
    f k ((panel p).P*u)=(panel p).stream (launch 0 w+u) (stop p-k) := by
  rw [g,ForwardQueue.encoded]
  exact congrFun ((panel p).clock (launch 0 w) u) _

theorem genuine.before (g : genuine p w f) (u h k : Nat) (a : k<depth p h) :
    compare f (panel p).P u h k=false := by
  have m := (boundary p h).2
  rw [compare,g.phase,g.phase,←Nat.add_assoc]
  have z := (panel p).periodic (launch 0 w+u) h 1 (stop p-k) (by omega)
  rw [Nat.mul_one] at z
  simp [z]

theorem genuine.hit (g : genuine p w f) (u h : Nat) :
    compare f (panel p).P u h (depth p h)=true := by
  rw [compare,g.phase,g.phase,←Nat.add_assoc,(boundary p h).2]
  have z := (panel p).stride (launch 0 w+u) h 1
  rw [Nat.mul_one] at z
  simp [z]

theorem genuine.found (g : genuine p w f) (u h : Nat) :
    f (depth p h) ((panel p).P*u)=
      (panel p).after ((code p).row w) u ((panel p).tap h) := by
  rw [g,(boundary p h).2]
  rfl

/-- The raw values agree with the two physical pop samples even
when all pending appends are deferred past the current address. -/
theorem genuine.deferred (g : genuine p w f) (u j k z : Nat) (a : k≤depth p (j+2)) :
    f k ((panel p).P*(u+2^(j+3)*z))=f k ((panel p).P*u) := by
  rw [g.phase,g.phase,←Nat.add_assoc]
  have m := (boundary p (j+2)).2
  have h := (panel p).decreasing (by omega : j+2<j+3)
  exact (panel p).periodic _ _ z _ (by omega)

theorem genuine.head (g : genuine p w f) {e j : Nat} {v : Word}
    (a : launch 0 w+e=launch j v) :
    fetch f (panel p).P e j (depth p (j+1)) (depth p (j+2))=v.head? := by
  let q := panel p
  have z : q.after ((code p).row w) e=q.deck j v := by
    rw [ForwardQueue.encoded,q.clock,a];rfl
  rw [fetch,g.found,g.found,first,second,q.plus,(q.plus _ (e+2^j)),q.plus,z]
  cases v with
  | nil =>
    have r (k : Nat) : q.after (q.deck k []) (2^k)=q.deck (k+1) [] := by
      rw [Queue.Panel.deck,q.clock,Queue.Panel.deck,
        Queue.vacant,Queue.vacant,Queue.repeated]
    rw [r,r,(q.touched ..).2,(q.touched ..).2]
    rfl
  | cons b v =>
    have u : q.after (q.deck j (b::v)) (skip j b)=q.deck (j+3) v := q.advance ..
    cases b with
    | true =>
      change q.after _ (2^j)=_ at u
      rw [u,(q.nextRay j v).1]
      rfl
    | false =>
      have h : q.after (q.deck j (false::v)) (2^j) (q.tap (j+1))=true := by
        rw [Queue.Panel.deck,q.clock,Queue.pause]
        exact (q.tagged ..).2
      rw [h,←q.plus,show 2^j+2^(j+1)=skip j false from rfl,u,(q.nextRay j v).2]
      rfl

end Rule30.ForwardSlice
