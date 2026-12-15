import Rule30.DoubleLiveRoutePathsList
import Rule30.TwoFeedbackCrossChoice

/-!
A three-level path verifier. At level 2 the current candidate has
passed all tests so far. Level 0 means failure, level 3 means some
earlier candidate succeeded. A literal changes just one symbol of
a fixed four-unit word. The final cross at a candidate boundary
combines both packet bits and starts another test.
-/
namespace Rule30.Two.Paths
open Ray (Label Table State)
open Feedback.Control (Level low high)
open Feedback.Control.Cross (Program eval cost compose add)

def level (won ok : Bool) : Level := if won then 3 else if ok then 2 else 0
def gate (b : Bool) : Program := [0,if b then 0 else 1,0,0]
def join : Program := [2,3]
def finish : Program := [0,1,2,0]

theorem gate_law (b won ok : Bool) :
    cost (gate b)=4 ∧ eval (gate b) (level won ok)=level won (ok && b) := by
  decide +revert +kernel

theorem join_law (won ok : Bool) :
    cost join=3 ∧ eval join (level won ok)=level (won || ok) true := by
  decide +revert +kernel

theorem finish_law (won : Bool) :
    cost finish=4 ∧ eval finish (level won true)=(if won then 0 else 2) := by
  decide +revert +kernel

theorem visible (won ok : Bool) :
    low (level won ok)=won ∧ high (level won ok)=(won || ok) ∧
      decide (level won ok=0)=(!(won || ok)) := by
  decide +revert

def literals {α : Type} (f : α → Bool) (u : List α) : Program :=
  u.flatMap (fun i => gate (f i))

theorem literals_cost {α : Type} (f : α → Bool) (u : List α) :
    cost (literals f u)=4*u.length := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    unfold literals at *
    rw [List.flatMap_cons,add,(gate_law _ false false).1,ih,List.length_cons];omega

theorem literals_eval {α : Type} (f : α → Bool) (u : List α) (won ok : Bool) :
    eval (literals f u) (level won ok)=level won (ok && u.all f) := by
  induction u generalizing ok with
  | nil => simp [literals,eval]
  | cons i u ih =>
    unfold literals at *
    rw [List.flatMap_cons,compose,(gate_law _ _ _).2,ih,List.all_cons,Bool.and_assoc]

variable {m : Nat} (p : Table m) (s : State m)

def clause (w : Path m) :=
  literals (read p s.x s.y) (draft (beginAt s.pc) w)

def scan (ws : List (Path m)) : Program := ws.flatMap (fun w => clause p s w++join)
def tape (h : Nat) := scan p s (paths m h)++finish

def duration (m h : Nat) := (8*h+7)*(7*(m+1))^h+4

theorem clause_cost (w : Path m) : cost (clause p s w)=8*w.length+4 := by
  rw [clause,literals_cost,width]
  omega

theorem clause_eval (w : Path m) (won : Bool) :
    eval (clause p s w) (level won true)=level won (valid p s w) := by
  rw [clause,literals_eval,Bool.true_and];rfl

theorem scan_cost (ws : List (Path m)) (h : Nat) (u : ∀ w ∈ ws, w.length=h) :
    cost (scan p s ws)=(8*h+7)*ws.length := by
  induction ws with
  | nil => simp [scan,cost]
  | cons w ws ih =>
    have g := ih (fun i e => u i (by simp [e]))
    unfold scan at g ⊢
    rw [List.flatMap_cons,add,add,clause_cost,(join_law false false).1,g,
      u w (by simp),List.length_cons,Nat.mul_succ]
    omega

theorem scan_eval (ws : List (Path m)) (won : Bool) :
    eval (scan p s ws) (level won true)=level (won || ws.any (valid p s)) true := by
  induction ws generalizing won with
  | nil => simp [scan,eval]
  | cons w ws ih =>
    unfold scan at *
    rw [List.flatMap_cons,compose,compose,clause_eval,(join_law _ _).2,ih,
      List.any_cons,Bool.or_assoc]

theorem timing (h : Nat) : cost (tape p s h)=duration m h := by
  rw [tape,add,scan_cost _ _ _ h (fun _ e => (member _ _).mp e),count,(finish_law false).1]
  rfl

theorem result (h : Nat) : eval (tape p s h) 2=
    if (paths m h).any (valid p s) then 0 else 2 := by
  rw [show (2:Level)=level false true by rfl,tape,compose,scan_eval,Bool.false_or,
    (finish_law _).2];rfl

theorem even (h : Nat) : low (eval (tape p s h) 2)=false := by
  rw [result];split <;> decide

theorem correct (h : Nat) : eval (tape p s h) 2=0 ↔
    ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  rw [result,← by_horizon,← exists_path]
  cases (paths m h).any (valid p s) <;> decide

end Rule30.Two.Paths
