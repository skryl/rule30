import Rule30.PacketBoundary

/-!
Motion in coordinates based at the last nonperiodic digit. The digit
itself supplies the selector. Two fixed relative tests, chosen by that
selector, determine the next digit and the distance moved.
-/
namespace Rule30.Diagonal.Packets
open Forward (act)

def branchBit (u : Tape) (j : Nat) :=
  if (u j).2 then (u (j+74)).1 else (u (j+125)).2

def stride (x y : Bool) := 228+4*x.toNat-4*y.toNat

def move (u : Tape) (j : Nat) := j + stride (u j).2 (branchBit u j)

theorem stride_range (x y : Bool) :
    stride x y = 224 ∨ stride x y = 228 ∨ stride x y = 232 := by
  cases x <;> cases y <;> decide

variable {u : Tape} {n m k j : Nat} {x : Bool} {w : Stream}

theorem Frame.digit (h : Frame u n x w) (s : Shape u n x) :
    u (front n x) = (true,x) := by
  cases x with
  | false => exact h.here
  | true => exact s.tail 0 (by decide)

theorem Frame.decision (h : Frame u n x w) (s : Shape u n x) :
    branchBit u (front n x) = act (w 0) x := by
  rw [branchBit,h.digit s]
  cases x with
  | false => exact h.fields.1
  | true =>
    have le := s.long
    rw [show front n true+74=n+70 by change n-4+74=n+70;omega]
    exact h.fields.2

theorem motion (x y : Bool) (le : 4 ≤ n) :
    front n x + stride x y = front (n+228) y := by
  cases x <;> cases y <;> simp [front,stride] <;> omega

theorem Frame.motion (h : Frame u n x w) (s : Shape u n x) :
    move u (front n x) = front (n+228) (act (w 0) x) := by
  rw [move,h.decision s,h.digit s]
  exact Packets.motion x _ s.long

/-- A local recurrence at the actual boundary. No step index,
command index or period is an argument of the recurrence. -/
theorem Frame.advance (h : Frame u n x w) (s : Shape u n x) (c : Cycle w m)
    (b : Boundary u j) :
    (u j).2 = x ∧ branchBit u j = act (w 0) x ∧
    Boundary (powers u 84) (move u j) ∧
    powers u 84 (move u j) = (true,branchBit u j) ∧
    j+224 ≤ move u j ∧ move u j ≤ j+232 := by
  rw [b.unique (h.last s c).boundary,h.motion s,h.decision s,h.digit s]
  have cycle : Cycle (fun i => w (i+1)) m := c.shifted 1
  have range := stride_range x (act (w 0) x)
  refine ⟨rfl,rfl,(h.next.last h.shape cycle).boundary,h.next.digit h.shape,?_⟩
  rw [← Packets.motion x _ s.long]
  omega

/-- The recurrence at all later stages in one run with a cyclic tail. -/
theorem autonomous (pos : 0 < k) (c : Cycle (shift w k) m) (z : Bool)
    (b : Boundary (powers (input z w) (84*k)) j) :
    let t := powers (input z w) (84*k)
    let v := powers (input z w) (84*(k+1))
    (t j).2 = track w z k ∧
    branchBit t j = track w z (k+1) ∧
    Boundary v (move t j) ∧ v (move t j) = (true,branchBit t j) ∧
    j+224 ≤ move t j ∧ move t j ≤ j+232 := by
  dsimp only
  rw [Nat.mul_succ,Sweep.powers_add,track]
  have e := (factor z w k).advance (shape z w pos) c b
  rwa [show shift w k 0 = w k by simp [shift]] at e

/-- Convert independent pairs of alternative values into commands. -/
def choices (a b : Nat → Bool) : Stream := fun i => Forward.options (a i) (b i)

theorem choose (a b : Nat → Bool) (z : Bool) (k : Nat) :
    track (choices a b) z (k+1) =
      if track (choices a b) z k then b k else a k := by
  have e (a b c : Bool) : act (Forward.options a b) c = if c then b else a := by
    cases a <;> cases b <;> cases c <;> decide
  rw [track]
  exact e _ _ _

/-- The smallest periodic example that changes the distance at every
step and continues to carry the initial register indefinitely. -/
def alternate : Stream := fun _ => 1

theorem negation (z : Bool) (k : Nat) : track alternate z (k+1) = !track alternate z k := by
  rw [track]
  cases track alternate z k <;> unfold alternate <;> decide

theorem alternate_cycle (k : Nat) : Cycle (shift alternate k) 1 :=
  ⟨by decide,fun _ => rfl⟩

theorem different (z : Bool) (k : Nat) :
    track alternate (!z) k = !track alternate z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [negation,negation,ih]

theorem two_fronts (pos : 0 < k)
    (a : Boundary (powers (input false alternate) (84*k)) n)
    (b : Boundary (powers (input true alternate) (84*k)) m) :
    n+4 = m ∨ m+4 = n := by
  have d : track alternate true k = !track alternate false k := different false k
  rw [a.unique (boundary pos (alternate_cycle k) false),
      b.unique (boundary pos (alternate_cycle k) true),d]
  cases track alternate false k <;> simp [front,cut] <;> omega

end Rule30.Diagonal.Packets
