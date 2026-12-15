import Rule30.TwoReachPoolCompact
import Rule30.DoubleLiveRoutePathsLatch

/-!
Direct compilation of the compatible prefixes to the physical
four-state path verifier. Each requested test contributes exactly
four command units whether true or false. Duration and shape are
fixed before inspecting the actual program and the two operands.
-/
namespace Rule30.Two.Reach.Pool
open Ray (Label State Table)
open Paths (Atom Path level literals)
open Feedback.Control (low)
open Feedback.Control.Cross (Program eval cost compose add)

variable {m : Nat}

def block (shorten : Bool) (p : Table m) (s : State m) (w : Path m) :=
  literals (Paths.read p s.x s.y) (clause shorten s.pc w)

def scan (shorten : Bool) (p : Table m) (s : State m) (ws : List (Path m)) :=
  ws.flatMap fun w => block shorten p s w ++ Paths.join

def tape (shorten : Bool) (p : Table m) (s : State m) (h : Nat) :=
  scan shorten p s (pool s.pc h) ++ Paths.finish

def duration (shorten : Bool) (q : Label m) (h : Nat) :=
  (4*width shorten m h+3)*(pool q h).length+4

def budget (shorten : Bool) (m h : Nat) := (4*width shorten m h+3)*cap m h+4

theorem length_bound (shorten : Bool) (q : Label m) (h : Nat) :
    duration shorten q h≤budget shorten m h :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (pool_bound q h)) _

theorem quadratic (q : Label m) (h : Nat) :
    duration true q h≤(8*(m+1)+23)*(choices m)^(m+1)*((h+1)*(h+2)/2)+4 := by
  refine Nat.le_trans (length_bound _ _ _) ?_
  unfold budget cap width
  rw [if_pos rfl,← Nat.mul_assoc,show 4*(2*(m+1)+5)+3=8*(m+1)+23 by omega]
  exact Nat.le_refl _

theorem scan_cost (shorten : Bool) (p : Table m) (s : State m)
    (ws : List (Path m)) (h : Nat) (g : ∀ w ∈ ws, w ∈ pool s.pc h) :
    cost (scan shorten p s ws)=(4*width shorten m h+3)*ws.length := by
  induction ws with
  | nil => simp [scan,cost]
  | cons w ws ih =>
    have e := ih (fun u v => g u (by simp [v]))
    unfold scan at e ⊢
    rw [List.flatMap_cons,add,add,block,Paths.literals_cost,
      clause_size _ (g _ List.mem_cons_self),(Paths.join_law false false).1,
      e,List.length_cons,Nat.mul_succ]
    omega

theorem timing (shorten : Bool) (p : Table m) (s : State m) (h : Nat) :
    cost (tape shorten p s h)=duration shorten s.pc h := by
  rw [tape,add,scan_cost _ _ _ _ h (fun _ e => e),(Paths.finish_law false).1]
  rfl

theorem scan_eval (shorten : Bool) (p : Table m) (s : State m) (ws : List (Path m)) (won : Bool) :
    eval (scan shorten p s ws) (level won true)=level (won || ws.any (Paths.valid p s)) true := by
  induction ws generalizing won with
  | nil => simp [scan,eval]
  | cons w ws ih =>
    unfold scan at *
    rw [List.flatMap_cons,compose,compose,block,Paths.literals_eval,clause_ok,
      Bool.true_and,(Paths.join_law _ _).2,ih,List.any_cons,Bool.or_assoc]

theorem result (shorten : Bool) (p : Table m) (s : State m) (h : Nat) :
    eval (tape shorten p s h) 2=
      if (pool s.pc h).any (Paths.valid p s) then 0 else 2 := by
  rw [show (2:Feedback.Control.Level)=level false true by rfl,
    tape,compose,scan_eval,Bool.false_or,(Paths.finish_law _).2]
  rfl

theorem even (shorten : Bool) (p : Table m) (s : State m) (h : Nat) :
    low (eval (tape shorten p s h) 2)=false := by
  rw [result];split <;> decide

theorem correct (shorten : Bool) (p : Table m) (s : State m) (h : Nat) :
    eval (tape shorten p s h) 2=0 ↔ ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  rw [result,← exists_path]
  cases (pool s.pc h).any (Paths.valid p s) <;> decide

end Rule30.Two.Reach.Pool
