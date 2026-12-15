import Rule30.TwoReachGrid

/-!
A prefix test records every outgoing edge and every unary guard. Its
syntax does not contain the halt test. The first H outgoing edges only
depend on input magnitudes truncated at H.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Atom Path Edge Place read shift history beginAt)
open Ray (Label State Table)

variable {m h i x y : Nat} {a : Place m} {s : State m}

def tests (a : Place m) : Path m → List (Atom m)
  | [] => []
  | e::w => .entry a.pc e :: Paths.flag a e.1 :: tests (shift a e) w

def last (a : Place m) : Path m → Label m
  | [] => a.pc
  | e::w => last (shift a e) w

theorem draft (a : Place m) (w : Path m) :
    Paths.draft a w=tests a w++[.terminal (last a w)] := by
  induction w generalizing a with
  | nil => rfl
  | cons e w ih => simp only [Paths.draft,tests,last,ih,List.cons_append]

theorem trace (p : Table m) (g : Paths.Realizes a s x y) (w : Path m) :
    (tests a w).all (read p x y)=true ↔ w=history p s w.length := by
  induction w generalizing a s with
  | nil => simp [tests,history]
  | cons e w ih =>
    rw [tests,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,
      ← and_assoc,Paths.read,g.valid,List.length_cons,history,List.cons.injEq]
    by_cases f : e=Paths.chosen p s
    · subst e
      rw [ih (g.after p)]
    simp [f]

theorem start_trace (p : Table m) (s : State m) (w : Path m) :
    (tests (beginAt s.pc) w).all (read p s.x s.y)=true ↔ w=history p s w.length :=
  trace p (by simp [Paths.Realizes,beginAt]) w

private theorem clipped_flag (p : Table m) (x y : Nat) (e : Edge m)
    (v : Inside a i) (u : i<h) :
    read p (min x h) (min y h) (Paths.flag a e.1)=read p x y (Paths.flag a e.1) := by
  unfold Inside at v
  rcases e with ⟨d,q⟩
  cases d <;> simp [Paths.flag,Paths.read] <;> omega

theorem clipped (p : Table m) (x y : Nat) (w : Path m)
    (v : Inside a i) (u : i+w.length≤h) :
    (tests a w).all (read p (min x h) (min y h))=(tests a w).all (read p x y) := by
  induction w generalizing i a with
  | nil => rfl
  | cons e w ih =>
    rw [List.length_cons] at u
    simp only [tests,List.all_cons,clipped_flag p x y e v (by omega : i<h),
      ih (v.move e) (by omega)]
    rfl

theorem history_append (p : Table m) (s : State m) (h : Nat) :
    history p s (h+1)=history p s h++[Paths.chosen p (iterateSource (step p) s h)] := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih =>
    rw [history,ih,history,iterateSource,List.cons_append]

end Rule30.Two.Reach.Pool
