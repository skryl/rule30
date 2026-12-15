import Rule30.TwoReachHighGrow
import Rule30.TwoReachHighSparseY

/-!
Both high flags are operands of the next arithmetic pair. Their
threshold is arbitrary. The feedback example also admits an
independent three-command implementation on an effective finite
patch of the same standard rotation background.
-/
namespace Rule30.Two.Reach.High
open Ray (State Table Label)

variable {m : Nat}

theorem zero (t n : Nat) (h : 0<t) :
    n=0 ↔ bucket t n=0 ∧ flag t n=false := by
  unfold flag
  rw [decide_eq_false_iff_not]
  by_cases a : t≤n
  · simp [a,show n≠0 by omega]
  rw [bucket,if_neg a]
  by_cases b : n<2
  · rw [if_pos b];simp [a]
  rw [if_neg b]
  split
  · omega
  split <;> omega

theorem tests (t : Nat) (p : Table m) (s : State m) (i : Nat) (h : 0<t) :
    let u := Pair.atStart p s i
    let a := aim t p s i
    (u.x=0 ↔ a/5%5=0 ∧ sample t p s i 7=false) ∧
    (u.y=0 ↔ a%5=0 ∧ sample t p s i 4=false) := by
  dsimp only
  have a := small t (Pair.atStart p s i).x
  have b := small t (Pair.atStart p s i).y
  have v : aim t p s i/5%5=bucket t (Pair.atStart p s i).x := by unfold aim tag;omega
  have w : aim t p s i%5=bucket t (Pair.atStart p s i).y := by unfold aim tag;omega
  rw [v,w,(physical t p s i).1,(physical t p s i).2]
  exact ⟨zero _ _ h,zero _ _ h⟩

def count (t : Nat) (q : Label m) : Nat → Nat
  | 0 => 0
  | j+1 => count t q j+(82+18*(pins t q (j/fields m) (j%fields m)).length)

theorem schedule (t : Nat) (p : Table m) (s : State m) (j : Nat) :
    Register.turns (program t p s) j=count t s.pc j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Register.turns,count,ih]
    simp only [program,Register.Instruction.length,query_cost]
    omega

theorem raw (t : Nat) (p : Table m) (s : State m) (i : Nat) :
    let n := count t s.pc (base m i)
    let x := Register.input (program t p s) (code t s)
    let u := Pair.atStart p s i
    run x (13*n) (-6*(n:Int)+7)=decide (t≤u.x) ∧
    run x (13*n) (-6*(n:Int)+4)=decide (t≤u.y) := by
  rw [←schedule t p s]
  exact physical t p s i

theorem common (t d n : Nat) (h : 0<t) :
    let x := sample t Feedback.table (Feedback.inlet t d) n
    x 7=Sparse.sample t d n 7 ∧ x 4=Sparse.sample t d n 4 := by
  obtain ⟨a,b⟩ := physical t Feedback.table (Feedback.inlet t d) n
  obtain ⟨c,e⟩ := Sparse.correspondence t d n h
  exact ⟨a.trans c.symm,b.trans e.symm⟩

end Rule30.Two.Reach.High
