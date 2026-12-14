import Rule30.CompassSpanPosition

/-!
A rule for choosing the next observation from the present moving row.
The support bound limits a scan through blank padding. It is updated
by the light cone, with no knowledge of the queue.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span
open Plan (Target)
open CTS (Config next halted)

structure Report where
  ticks : Nat
  empty : Bool
  alarm : Bool

abbrev Reader := Nat → Row → Report

def Correct (p : Target) (State : Config p.prog → Row → Prop) (r : Reader) : Prop :=
  ∀ {c x B}, State c x → covers x B →
    let g := r B x
    (g.empty=true ↔ halted c) ∧ (g.alarm=true ↔ p.marked c) ∧
    (¬halted c → 0<g.ticks) ∧ State (next c) (Ruler.frame x g.ticks)

def time (r : Reader) (B : Nat) (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let t := time r B x k
    t+(r (B+2*t) (Ruler.frame x t)).ticks

def output (r : Reader) (B : Nat) (x : Row) (k : Nat) :=
  let t := time r B x k
  r (B+2*t) (Ruler.frame x t)

theorem successor {C : Type} (f : C → C) (c : C) (n : Nat) :
    iterateSource f c (n+1)=f (iterateSource f c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (f c)

variable {p : Target} {State : Config p.prog → Row → Prop} {r : Reader}
  {c : Config p.prog} {x : Row} {B : Nat}

theorem invariant (a : Correct p State r) (h : State c x) (g : covers x B) (n : Nat) :
    State (iterateSource next c n) (Ruler.frame x (time r B x n)) := by
  induction n with
  | zero =>
    have z : Ruler.frame x 0=x := by funext i; simp [Ruler.frame,run]
    rw [time,z]
    exact h
  | succ n ih =>
    rw [successor,time,Ruler.add]
    exact (a ih (widened g _)).2.2.2

theorem advance (a : Correct p State r) (h : State c x) (g : covers x B)
    {n : Nat} (b : ¬halted (iterateSource next c n)) :
    time r B x n < time r B x (n+1) := by
  rw [time]
  exact Nat.lt_add_of_pos_right ((a (invariant a h g n) (widened g _)).2.2.1 b)

theorem marked (a : Correct p State r) (h : State c x) (g : covers x B) :
    Halts next p.marked c ↔ ∃ n, (output r B x n).alarm=true := by
  exact exists_congr fun n => (a (invariant a h g n) (widened g _)).2.1.symm

theorem empty (a : Correct p State r) (h : State c x) (g : covers x B) :
    Halts next halted c ↔ ∃ n, (output r B x n).empty=true := by
  exact exists_congr fun n => (a (invariant a h g n) (widened g _)).1.symm

end Rule30.Rotor.Front.Pair.Compass.Span
