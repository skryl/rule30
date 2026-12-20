import Rule30.BobbinRelayRailFifteenBranchPickFlipResetPeriod

/-!
The same stock can alternate changes with zero tests. The flag is
generated on this orbit, then controls the next updates. The only
legality condition forbids asking for decrement at zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
open RingScan Carry Shadow.Control Counter
open Machine (Store)
set_option Elab.async false
set_option maxHeartbeats 4000000

def result (f : Program) (j : Nat) (v : Store) : Nat → Store
  | 0 => v
  | k+1 => (f (j+k)).apply (result f j v k)

def Legal (f : Program) (j : Nat) (v : Store) (k : Nat) :=
  ∀r<k,(f (j+r)).ok (result f j v r)

structure Ready (x : Tape) (n : Nat) (v : Store) (s : Tape) : Prop where
  carries : At x n (line v.1 v.2)
  tail : drop x n=s

variable {f : Program} {j n k : Nat} {x : Tape} {v : Store} {b : Bool}

theorem Ready.advance (r : Ready x n v (feed f j)) (ok : (f j).ok v) :
    Ready (passes x (f j).cost) (n+(f j).width) ((f j).apply v) (feed f (j+1)) := by
  obtain ⟨a,c⟩ := (f j).run r.carries (r.tail.trans (expose _ _)) ok
  exact ⟨a,c⟩

theorem Ready.run (r : Ready x n v (feed f j)) (ok : Legal f j v k) :
    Ready (passes x (spent f j k)) (n+distance f j k)
      (result f j v k) (feed f (j+k)) := by
  induction k with
  | zero => exact r
  | succ k ih =>
    have y := (ih (fun i l => ok i (by omega))).advance (ok k (by omega))
    rw [(endStep f j k).1,(endStep f j k).2,passes_add,←Nat.add_assoc,result]
    exact y

def cursor (f : Program) (k : Nat) := 37+distance f 0 k
def count (b : Bool) (f : Program) (k : Nat) := (result f 0 (b,0) k).2
def flag (b : Bool) (f : Program) (k : Nat) := (result f 0 (b,0) k).1

theorem execute (ok : Legal f 0 (b,0) k) :
    Ready (passes (seed b f) (spent f 0 k)) (cursor f k)
      (result f 0 (b,0) k) (feed f k) := by
  have r : Ready (seed b f) 37 (b,0) (feed f 0) :=
    ⟨Short.Growth.Shift.boot b _,Rec.tail _ _ _⟩
  simpa only [Nat.zero_add] using r.run ok

theorem bound (f : Program) (j k : Nat) (v : Store) :
    (result f j v k).2≤v.2+k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [result]
    exact Nat.le_trans (Order.count _ _) (Nat.succ_le_succ ih)

theorem Ready.signal (r : Ready x n v (feed f j)) (z : f j=.test) :
    passes x 3 (n+19)=(v.2==0) := by
  have y := r.tail.trans (expose _ _)
  rw [z] at y
  exact contact r.carries y

theorem Ready.redirect (r : Ready x n v (feed f j)) (z : f j=.test) (a : Bool)
    (ok : Legal f (j+1) (a,0) k) :
    Ready (passes (replace (passes x 3) (n+19) a) (1+spent f (j+1) k))
      (n+104+distance f (j+1) k) (result f (j+1) (a,0) k) (feed f (j+1+k)) := by
  have y := r.tail.trans (expose _ _)
  rw [z] at y
  have q := force (s:=feed f (j+1)) r.carries y a
  have e : Ready (passes (replace (passes x 3) (n+19) a) 1) (n+104) (a,0)
      (feed f (j+1)) := ⟨q.1,q.2⟩
  rw [passes_add]
  exact e.run ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
