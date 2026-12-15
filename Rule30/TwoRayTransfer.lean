import Rule30.TwoRayCode

/-!
The reader uses the physical output of the selector to choose the
next label. A unary lane needs at most one slot of lookahead or one
slot of history. Every requested output cell is obtained directly
from a current cell, a neighbouring data slot, or a fixed header.
The register values need never be converted to natural numbers.
-/
namespace Rule30.Two.Ray
open Arithmetic
variable {m : Nat}

def branch (q : Label m) (inst : Instr (Label m)) (v : Bool) : Label m :=
  match inst with
  | .incX r | .incY r => r
  | .decX a b | .decY a b => if v then b else a
  | .halt => q

def push (x : Tape) : Tape
  | 0 => true
  | i+1 => x i

def pop (x : Tape) : Tape := fun i => x (i+1)

def feed (op : Instr (Label m)) (left : Bool) (x : Tape) : Tape :=
  match op, left with
  | .incX _, true | .incY _, false => push x
  | .decX _ _, true | .decY _ _, false => pop x
  | _, _ => x

def send (p : Table m) (z : Row) (x : Bool) :=
  feed (p (label m z)) x (lane m x z)

def next (p : Table m) (z : Row) :=
  branch (label m z) (p (label m z)) (answer z)

def request (p : Table m) (z : Row) :=
  pack p (next p z) (send p z true) (send p z false)

theorem push_unary (n : Nat) : push (unary n)=unary (n+1) := by
  funext j
  cases j with
  | zero => exact (decide_eq_true (Nat.zero_lt_succ _)).symm
  | succ i => simp [push,unary]

theorem pop_unary (n : Nat) : pop (unary n)=unary (n-1) := by
  funext j
  simp only [pop,unary,decide_eq_decide]
  omega

variable {p : Table m} {c : State m} {t : Nat}

theorem Holds.output (h : Holds p c t) :
    answer (bank t)=decide (count c (selects (p c.pc))=0) := by
  rw [h.gate.output]
  have e (n : Nat) : (!unary n 0)=decide (n=0) := by cases n <;> simp [unary]
  cases selects (p c.pc)
  · exact e c.y
  exact e c.x

theorem Holds.next (h : Holds p c t) : Ray.next p (bank t)=(step p c).pc := by
  rw [Ray.next,h.label,h.output,step]
  cases p c.pc <;> simp only [selects,branch,count,Bool.false_eq_true,
    if_false,if_true,decide_eq_true_eq]
  all_goals split <;> rfl

theorem Holds.send (h : Holds p c t) (x : Bool) :
    Ray.send p (bank t) x=unary (count (step p c) x) := by
  rw [Ray.send,h.label,h.lane,step]
  cases p c.pc <;> cases x <;> simp only [feed,count,Bool.false_eq_true,if_false,
    if_true,push_unary,pop_unary]
  all_goals split <;> simp_all only [Nat.zero_sub]

theorem Holds.request (h : Holds p c t) :
    Ray.request p (bank t)=code p (step p c) := by
  rw [Ray.request,h.next,h.send,h.send]
  rfl

/-- First jointly missing slot, with finite fuel. The position t of
the original orbit bounds the lengths without knowledge of the input. -/
def endOf (p : Table m) (z : Row) (fuel : Nat) :=
  Odometer.first (fun i => !(send p z true i || send p z false i)) fuel

def span (p : Table m) (z : Row) (fuel : Nat) :=
  8+m+2*endOf p z fuel

theorem Holds.length (h : Holds p c t) (x : Bool) : count c x≤t+1 := by
  apply Classical.byContradiction
  intro b
  have a : bank t (Transit.Post.ray (index m x (t+1)))=true :=
    (h.bit x (by omega : t+1≤count c x)).trans (decide_eq_true (by omega))
  have u := Transit.Post.rays.upper (index m x (t+1))
  rw [Transit.Post.base.1] at u
  unfold bank Ruler.frame at a
  have l : Transit.Post.ray (index m x (t+1))+↑t<14-↑t := by
    cases x <;> simp only [index,Bool.false_eq_true,if_false,if_true] at * <;> omega
  have d := (Transit.Post.edge.after t).2 _ l
  rw [a] at d
  contradiction

theorem Holds.limit (h : Holds p c t) :
    max (step p c).x (step p c).y≤t+2 := by
  have a : c.x≤t+1 := h.length true
  have b : c.y≤t+1 := h.length false
  rw [step]
  cases p c.pc <;> simp only <;> first | omega | split <;> simp only <;> omega

theorem Holds.span (h : Holds p c t) :
    Ray.span p (bank t) (t+2)=size (step p c) := by
  let n := max (step p c).x (step p c).y
  let f := fun i => !(Ray.send p (bank t) true i || Ray.send p (bank t) false i)
  have e (i : Nat) : f i=decide (n≤i) := by
    rw [Bool.eq_iff_iff]
    simp [f,h.send,unary,count,n]
    omega
  have a : n≤t+2 := h.limit
  have b : Odometer.first f (t+2)=n := by
    obtain ⟨d,l,q⟩ := Odometer.first_spec f (t+2)
    by_cases y : n<Odometer.first f (t+2)
    · have u : f n=false := l _ y
      rw [e,decide_eq_true (Nat.le_refl _)] at u
      contradiction
    by_cases u : n≤Odometer.first f (t+2)
    · omega
    have := q ((e _).trans (decide_eq_false u))
    omega
  exact congrArg (fun i => 8+m+2*i) b

end Rule30.Two.Ray
