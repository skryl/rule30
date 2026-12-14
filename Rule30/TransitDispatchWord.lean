import Rule30.TransitDispatch

/-!
A single controlled word operates any flat controller and any family of
flat data gates. The dispatch uses the old controller state. For every
initial state and any spacer values, repeating that word follows the
same program, with the data from each step used as input at the next.
-/
namespace Rule30.Controlled.Exact.Lift.Dispatch
open Arithmetic Codes

variable {n m : Nat} {f : Transform} {u : Tape → Transform}

def layout (n : Nat) (x y z : Tape) := join (n+2) (join n x y) z

def memory (f : Transform) (u : Tape → Transform) (x z : Tape) : Nat → Tape
  | 0 => z
  | k+1 => u (iterate f k x) (memory f u x z k)

theorem layout_eq (n : Nat) (x y z : Tape) :
    Agree n (layout n x y z) x :=
  fun i lt => (head (n+2) _ z i (by omega)).trans (head n x y i lt)

theorem update (t : Unitriangular f) (d : Reads n u) (x y z : Tape) :
    action n f u (layout n x y z) = layout n (f x) y (u x z) := by
  funext i
  have e := layout_eq n x y z
  rw [action,d _ _ e,show shift (n+2) (layout n x y z) = z from tail ..]
  by_cases hi : i<n
  · rw [if_pos hi,t.preserve e i hi,layout_eq n _ _ _ i hi]
  rw [if_neg hi]
  by_cases hj : i<n+2 <;> simp [layout,join,hi,hj]

theorem execute (t : Unitriangular f) (d : Reads n u) (x y z : Tape) (k : Nat) :
    iterate (action n f u) k (layout n x y z) = layout n (iterate f k x) y (memory f u x z k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change action n f u (iterate (action n f u) k (layout n x y z)) = _
    rw [ih,update t d];rfl

theorem compile (p : Profile .clear n f) (d : Reads n u)
    (g : ∀ x, Profile .clear m (u x)) :
    ∃ w : Transit.Word, w.length % 2^(n+2+m) = 0 ∧
      ∀ (x y z : Tape) k, Agree (n+2+m)
        (iterate (scan w) k (layout n x y z))
        (layout n (iterate f k x) y (memory f u x z k)) := by
  have t := tri p.tri d (fun x => (g x).tri)
  have h := flat p.flat d (fun x => (g x).flat)
  obtain ⟨w,q,v⟩ := (classification t).mp ((flat_iff t).mp h)
  have e : Same (n+2+m) (scan w) (action n f u) := v
  refine ⟨w,by simpa using q,fun x y z k => ?_⟩
  rw [← execute p.tri d]
  exact e.iter (packet _) _ _

/-- Ask for a controlled NOT on two data cells only when the first
three controller cells are all high. No value is specified for the
other outputs. -/
def target (d : Nat) (x : Tape) :=
  x (4+d) ^^ (x 0 && x 1 && x 2 && x (3+d))

/-- This obstruction holds for every clock and every boundary word. -/
theorem too_close {d : Nat} (short : d<2) (w : Transit.Word) :
    ¬ ∀ x, scan w x (4+d) = target d x := by
  intro good
  have diff (i r : Nat) (e : i+2*r=4+d) :
      chain i r (fun x => !target d x) (fun _ => true) =
      chain i r (fun x => !target d x) (fun j => decide (j≠0)) := by
    have z : column (scan w) (i+2*r) = fun x => !target d x := by
      funext x;rw [column,e,good]
    rw [← z,recorded (5+d) w i r (by omega),recorded (5+d) w i r (by omega)]
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · exact Bool.noConfusion (show true = false from diff 2 1 rfl)
  exact Bool.noConfusion (show true = false from diff 1 2 rfl)

theorem gap_iff (d : Nat) :
    (∃ w : Transit.Word, ∀ x, scan w x (4+d) = target d x) ↔ 2≤d := by
  constructor
  · rintro ⟨w,h⟩
    exact Nat.le_of_not_gt (fun lt => too_close lt w h)
  intro le
  let c : Test := fun x => x 0 && x 1 && x 2
  have small : Small (d+1) c :=
    fun x y e => by unfold c;rw [e 0 (by omega),e 1 (by omega),e 2 (by omega)]
  have legal : Admissible (4+d) (times (bit (3+d)) c) := by
    rw [show 4+d=(d+2)+2 by omega,show 3+d=d+2+1 by omega]
    exact (no_last small).top
  let v := gateProgram _ _ legal
  refine ⟨v.program.word (5+d),fun x => ?_⟩
  rw [v.program.correct _ _ _ (by omega),gate,put_here,times,Bool.and_comm]
  rfl

theorem physical_too_close {d : Nat} (short : d<2) (y : Transit.X) (t : Nat) :
    ¬ ∀ x, run (Transit.seed (5+d) y x) t (↑t-↑(4+d:Nat)) = target d x := by
  intro eq
  apply too_close short (Transit.path y t)
  intro x
  rw [← Transit.register (5+d) y x t (4+d) (by omega),eq]

end Rule30.Controlled.Exact.Lift.Dispatch
