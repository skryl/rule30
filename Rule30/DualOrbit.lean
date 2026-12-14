import Rule30.DualPeriod

/-!
The two initial bits occupy the same two sites for all scripts. Every
packet produces the next physical command. The prefix before the live
command can be arbitrary at every return.
-/
namespace Rule30.Twin.Dual
open RingScan

def input (p : Program) (s : Pair) := put (patch zero s) 40 (stream p)
def address (k : Nat) := 70*k

def eval (p : Program) (s : Pair) : Nat → Pair
  | 0 => s
  | k+1 => p k (eval p s k)

def stage (p : Program) (s : Pair) (k : Nat) := passes (input p s) (6*k)

variable (p : Program) (s : Pair)

theorem initial : Entry (input p s) 0 s (stream p) := by
  refine ⟨⟨zero,fun j h => ?_⟩,?_⟩
  · rw [Nat.zero_add,input,put,if_pos h]
  funext i
  rw [Loop.drop,input,put,if_neg (by omega),show 0+40+i-40=i by omega]

theorem step_at (k : Nat) : address (k+1)=address k+70 := by
  unfold address;omega

theorem later (k : Nat) : stage p s (k+1)=passes (stage p s k) 6 := by
  rw [stage,stage,Nat.mul_succ,passes_add]

theorem invariant (k : Nat) :
    Entry (stage p s k) (address k) (eval p s k) (stream (shift p k)) := by
  induction k with
  | zero =>
    rw [show shift p 0=p by funext j;rw [shift,Nat.zero_add]]
    exact initial _ _
  | succ k ih =>
    rw [shifted] at ih
    rw [step_at,later,eval,← action (p k)]
    exact ih.transfer

theorem running (k : Nat) :
    Entry (stage p s k) (address k) (eval p s k)
      (attach (compile (p k)) (stream (shift p (k+1)))) := by
  have a := invariant p s k
  rw [shifted] at a
  exact a

theorem assembled (k : Nat) (j : Nat) (a : j<40) :
    stage p s (k+1) (address (k+1)+j)=label (eval p s (k+1)) j := by
  rw [later,step_at,(running _ _ _).finish.1 j a,action,eval]

theorem original (t : Pair) : input p t=set (input p s) 0 t := by
  funext i
  rw [input,input,put,set,put]
  by_cases h : i<40
  · rw [if_pos h,if_pos h,patch,patch,set,set]
    split <;> first | rfl | split <;> rfl
  rw [if_neg h,if_neg (by omega),if_neg (by omega),if_neg h]

theorem same_stream (t : Pair) (k i : Nat) (h : address k+40≤i) :
    stage p s k i=stage p t k i := by
  rw [show i=address k+40+(i-(address k+40)) by omega]
  exact congrFun ((invariant p s k).rest.trans (invariant p t k).rest.symm) _

theorem identical_later {q : Program} (t : Pair) (n : Nat) (h : ∀ k≥n,p k=q k) :
    ∀ i≥40+82*n,input p s i=input q t i := by
  intro i a
  rw [input,input,put,put,if_neg (by omega),if_neg (by omega)]
  exact agrees_forever n h _ (by omega)

end Rule30.Twin.Dual
