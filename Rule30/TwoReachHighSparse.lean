import Rule30.TwoReachHighFeedback
import Rule30.TwoReachDwellTail
import Rule30.TwoReachFirstEdit

/-!
A direct unary specialization of the feedback circuit. Three high
commands among rotations suffice. A carried alternative remains
fixed under every group, including all three high commands.
-/
namespace Rule30.Two.Reach.High.Sparse
open Rule30.Two.Feedback.Five (State eval compose packet)
open Rule30.Two.Feedback.Five.Serial (Input words)
open First

def late (t d : Nat) := d+2*(t-1)
def first (d : Nat) := 2*d
def last (t d : Nat) := 2*late t d+1

def feed (t d : Nat) : Input := fun j =>
  decide (j=10*first d ∨ j=10*last t d ∨ j=10*last t d+5)

def input (t d : Nat) := Dense.row (feed t d) 3

def duration (n : Nat) := 390*n
def origin (n : Nat) : Int := -180*(n:Int)
def sample (t d n : Nat) : Row := fun j => run (input t d) (duration n) (origin n+j)

theorem order (t d : Nat) : first d<last t d := by unfold first last late;omega

def turn (s : State) : State := [2,3,1,0,4][s.val]!

def word (u v : Bool) := [u,false,false,false,false,v,false,false,false,false]

theorem gate (u v : Bool) (s : State) : eval (word u v) s=
    let a := if u then turn s else s
    if v then turn a else a := by
  decide +revert +kernel

theorem cut (t d k : Nat) :
    words (Dense.drop (feed t d) (10*k)) 10=
      word (decide (k=first d ∨ k=last t d)) (decide (k=last t d)) := by
  have u : feed t d (10*k)=decide (k=first d ∨ k=last t d) := by
    rw [feed,decide_eq_decide];omega
  have v : feed t d (10*k+5)=decide (k=last t d) := by rw [feed,decide_eq_decide];omega
  have low (j : Nat) (a : 0<j) (b : j<10) (c : j≠5) :
      feed t d (10*k+j)=false := by rw [feed,decide_eq_false (by omega)]
  rw [words,show List.range 10=[0,1,2,3,4,5,6,7,8,9] by rfl]
  simp only [List.map_cons,List.map_nil,Dense.drop,Nat.add_zero,u,v,word]
  rw [low 1 (by decide) (by decide) (by decide),low 2 (by decide) (by decide) (by decide),
    low 3 (by decide) (by decide) (by decide),low 4 (by decide) (by decide) (by decide),
    low 6 (by decide) (by decide) (by decide),low 7 (by decide) (by decide) (by decide),
    low 8 (by decide) (by decide) (by decide),low 9 (by decide) (by decide) (by decide)]

def trace (t d n : Nat) : State :=
  if n≤first d then 3 else if n≤last t d then 0 else 1

theorem state (t d n : Nat) : eval (words (feed t d) (10*n)) 3=trace t d n := by
  induction n with
  | zero => rw [trace,if_pos (Nat.zero_le _)];rfl
  | succ n ih =>
    have a := order t d
    rw [Nat.mul_succ,Dense.words_join,compose,ih,cut,gate,trace,trace]
    by_cases e : n=first d
    · rw [decide_eq_true (Or.inl e),decide_eq_false (by omega)]
      simp only [if_true,Bool.false_eq_true,if_false]
      rw [if_pos (by omega),if_neg (by omega),if_pos (by omega)];rfl
    by_cases b : n=last t d
    · rw [decide_eq_true (Or.inr b),decide_eq_true b]
      simp only [if_true]
      rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)];rfl
    rw [decide_eq_false (by omega),decide_eq_false b]
    simp only [Bool.false_eq_true,if_false]
    by_cases h : n≤first d
    · rw [if_pos h,if_pos (by omega)]
    rw [if_neg h,if_neg (show ¬n+1≤first d by omega)]
    by_cases l : n≤last t d
    · rw [if_pos l,if_pos (by omega)]
    rw [if_neg l,if_neg (by omega)]

theorem lock (t d n j : Nat) : eval (words (Dense.drop (feed t d) (10*n)) (10*j)) 4=4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,Dense.words_join,compose,ih,
      show Dense.drop (Dense.drop (feed t d) (10*n)) (10*j)=Dense.drop (feed t d) (10*(n+j))
        by funext i;unfold Dense.drop;rw [Nat.mul_add,Nat.add_assoc],cut,gate]
    cases decide (n+j=first d ∨ n+j=last t d) <;> cases decide (n+j=last t d) <;> rfl

theorem signal (t d n : Nat) :
    sample t d n 7=decide (last t d<n) ∧ sample t d n 4=decide (n≤first d) := by
  have a := order t d
  have bit (j : Nat) (l : j<8) : sample t d n j=(packet (trace t d n)).testBit j := by
    rw [sample,duration,origin,input,show 390*n=39*(10*n) by omega,
      show -180*(n:Int)+j=j-18*↑(10*n:Nat) by omega,Dense.bit _ _ _ _ l,state]
  change sample t d n ↑(7:Nat)=_ ∧ sample t d n ↑(4:Nat)=_
  rw [bit 7 (by decide),bit 4 (by decide),trace]
  split
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)];exact ⟨rfl,rfl⟩
  split
  · rw [decide_eq_false (by omega),decide_eq_false (by omega)];exact ⟨rfl,rfl⟩
  rw [decide_eq_true (by omega),decide_eq_false (by omega)]
  exact ⟨rfl,rfl⟩

end Rule30.Two.Reach.High.Sparse
