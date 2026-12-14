import Rule30.ForwardStorageStock

/-!
One invariant for all addresses. At each step the last written
value selects the next cell. All unused pairs remain independent
and intact. Both local substitutions and the ordinary trajectory
obey the same transition law.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

def stage (x : Tape) (i : Nat) := passes x (2*i)

def route (p : Script) (i : Nat) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => select (route p i s k) (toggle (route p i s k) (p (i+k)))

def address (h : Pair) (p : Script) (i : Nat) := route p 0 (first h) i

def result (h : Pair) (p : Script) (i : Nat) := toggle (address h p i) (p i)

structure View (x : Tape) (i : Nat) (s : Bool) (d : Pair) : Prop where
  incoming : x (base i-1)=s
  marker : x (base i)=s
  data : read x (base i)=toggle s d
  clear : x (base i+49)=false

structure Sent (x : Tape) (i : Nat) (s : Bool) : Prop where
  stored : x (base i+38)=s
  delivered : x (base i+49)=s

variable {x y : Tape} {i : Nat} {s : Bool} {d : Pair} {p : Script}

theorem View.agree (a : View x i s d) (b : ∀ j<base i+50,y j=x j) : View y i s d := by
  refine ⟨(b _ (by omega)).trans a.incoming,(b _ (by omega)).trans a.marker,?_,
    (b _ (by omega)).trans a.clear⟩
  rw [← a.data,read,read,b _ (by omega),b _ (by omega)]

theorem Sent.agree (a : Sent x i s) (b : ∀ j<base i+50,y j=x j) : Sent y i s :=
  ⟨(b _ (by omega)).trans a.stored,(b _ (by omega)).trans a.delivered⟩

theorem next (x : Tape) (n : Nat) : stage x (n+1)=twice (stage x n) := by
  rw [stage,Nat.mul_succ,passes_add];rfl

theorem sum (x : Tape) (m n : Nat) : stage x (m+n)=stage (stage x m) n := by
  rw [stage,Nat.mul_add,passes_add];rfl

theorem Ready.view (a : Ready x p i s) : View (twice x) i s (p i) := by
  have t := a.packet.sample.2.2
  refine ⟨carry _ _ _ ?_,t.2.1,t.1,t.2.2⟩
  rw [show base i-1+1=base i by unfold base;omega]
  exact a.arrive

theorem Ready.advance (a : Ready x p i s) (k : Nat) :
    Ready (stage x k) p (i+k) (route p i s k) := by
  induction k with
  | zero => exact a
  | succ k ih => rw [next,← Nat.add_assoc,route];exact ih.transfer

variable (h : Pair) (p : Script) (i : Nat)

theorem active : Ready (stage (seed h p) i) p i (address h p i) := by
  have q := (initial h p).advance i
  rw [Nat.zero_add] at q
  exact q

theorem decision : address h p (i+1)=select (address h p i) (result h p i) := by
  rw [address,route,Nat.zero_add]
  rfl

theorem ordinary : View (stage (seed h p) (i+1)) i (address h p i) (p i) := by
  rw [next]
  exact (active h p i).view

theorem relayed : Sent (stage (seed h p) (i+2)) i (address h p (i+1)) := by
  rw [decision,show i+2=i+1+1 by omega,next,next]
  exact ⟨(active h p i).packet.transfer.2.1,(active h p i).packet.transfer.2.2⟩

/-- The two-cell diagnostic on a mathematical sample. -/
def test (h : Pair) (p : Script) (i : Nat) (e : Pair) :=
  write (stage (seed h p) (i+1)) (base i) e

def choice (h : Pair) (p : Script) (i : Nat) (e : Pair) := select (address h p i) e

theorem resume (e : Pair) : Ready (test h p i e) p (i+1) (choice h p i e) := by
  rw [test,next]
  exact (active h p i).substitute e

theorem reroute (e : Pair) : Sent (stage (test h p i e) 1) i (choice h p i e) := by
  rw [test,next]
  have q := ((active h p i).packet.route e).2
  exact ⟨q.1,q.2⟩

theorem response (e : Pair) (k : Nat) :
    View (stage (test h p i e) (k+1)) (i+1+k)
      (route p (i+1) (choice h p i e) k) (p (i+1+k)) := by
  rw [next]
  exact ((resume h p i e).advance k).view

theorem unused (e : Pair) (k : Nat) :
    Loop.drop (stage (test h p i e) k) (base (i+1+k))=stream (shift p (i+1+k)) :=
  ((resume h p i e).advance k).supplies

end Rule30.Twin.Dual.Storage
