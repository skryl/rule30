import Rule30.TwoReachRegister
import Rule30.TwoReachFirstEdit

/-!
Two unary operands appear once each. A five-command group without
a marker acts as identity. In the two marked groups the order of
the two permutations depends on the relative input positions.
-/
namespace Rule30.Two.Reach.Marker
open Feedback.Five (State eval packet compose)
open Feedback.Five.Serial (Input words)
open First
open Barrington (Cycle)

def left (m : Bool) (x : Nat) := 5*x+(if m then 0 else 2)
def right (m : Bool) (y : Nat) := 5*y+(if m then 2 else 3)

def feed (m : Bool) (x y : Nat) : Input := fun j => decide (j=left m x ∨ j=right m y)

theorem disjoint (m : Bool) (x y : Nat) : left m x≠right m y := by
  cases m <;> simp only [left,right,Bool.false_eq_true,if_false,if_true] <;> omega

theorem occurs (m : Bool) (x y n : Nat) :
    feed m x y (left m n)=decide (n=x) ∧
    feed m x y (right m n)=decide (n=y) := by
  simp only [feed,decide_eq_decide]
  cases m <;> simp only [left,right,Bool.false_eq_true,if_false,if_true] <;> omega

def group (m a b : Bool) :=
  if m then [a,false,b,false,false] else [false,false,a,b,false]

theorem section_eq (m : Bool) (x y n : Nat) :
    words (Dense.drop (feed m x y) (5*n)) 5=
      group m (decide (n=x)) (decide (n=y)) := by
  rw [words,show List.range 5=[0,1,2,3,4] by rfl]
  cases m <;> simp only [List.map_cons,List.map_nil,Dense.drop,feed,group,
    left,right,Bool.false_eq_true,if_false,if_true]
  all_goals
    simp only [List.cons.injEq,decide_eq_decide,decide_eq_false_iff_not,and_true]
    omega

def first (m : Bool) (s : State) := eval (group m true false) s
def second (m : Bool) (s : State) := eval (group m false true) s

theorem gate (m a b : Bool) (s : State) :
    eval (group m a b) s=
      let z := if a then first m s else s
      if b then second m z else z := by
  decide +revert +kernel

def order (m rev : Bool) (s : State) :=
  if rev then first m (second m s) else second m (first m s)

def trace (m : Bool) (x y n : Nat) (s : State) :=
  if n≤x then if n≤y then s else second m s
  else if n≤y then first m s else order m (decide (y<x)) s

theorem seen (m : Bool) (x y n : Nat) (s : State) :
    eval (words (feed m x y) (5*n)) s=trace m x y n s := by
  induction n with
  | zero => rw [trace,if_pos (Nat.zero_le _),if_pos (Nat.zero_le _)];rfl
  | succ n ih =>
    rw [Nat.mul_succ,Dense.words_join,compose,ih,section_eq,gate]
    unfold trace order
    dsimp only
    simp only [decide_eq_true_eq]
    repeat' first | rfl | omega | split

theorem result (m : Bool) {x y n : Nat} (u : x<n) (v : y<n) (s : State) :
    eval (words (feed m x y) (5*n)) s=order m (decide (y<x)) s := by
  rw [seen,trace,if_neg (by omega),if_neg (by omega)]

def bits (u v : Bool) : Register.Reg :=
  ⟨u.toNat+2*v.toNat,by cases u <;> cases v <;> decide⟩

def pack (u v : Bool) := Register.encode (bits u v)

theorem sites (u v : Bool) :
    (packet (pack u v)).testBit 7=u ∧ (packet (pack u v)).testBit 4=v := by
  decide +revert +kernel

theorem flip (u v b : Bool) :
    eval [false,false] (order false b (pack u v))=pack u (v ^^ b) := by
  decide +revert +kernel

def duration (n : Nat) := 5*n+2
def moves (x y n : Nat) := words (feed false x y) (duration n)

theorem split (x y n : Nat) :
    moves x y n=words (feed false x y) (5*n)++[false,false] := by
  rw [moves,duration,Dense.words_join]
  have h (j : Nat) (hj : j<2) : feed false x y (5*n+j)=false := by
    simp only [feed,decide_eq_false_iff_not,left,right,Bool.false_eq_true,if_false];omega
  simp only [words,show List.range 2=[0,1] by rfl]
  simp only [List.map_cons,List.map_nil,Dense.drop,h 0 (by decide),h 1 (by decide)]

theorem compare {x y n : Nat} (a : x<n) (b : y<n) (u v : Bool) :
    eval (moves x y n) (pack u v)=pack u (v ^^ decide (y<x)) := by
  rw [split,compose,result _ a b,flip]

def beginCycle (s : State) : State := [0,4,1,3,2][s.val]!
def endCycle (s : State) : State := [4,1,3,2,0][s.val]!

theorem rotate (s : State) (b : Bool) :
    endCycle (order true b (beginCycle s))=Cycle.a.effect b s := by
  decide +revert +kernel

end Rule30.Two.Reach.Marker
