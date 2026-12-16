import Rule30.Basic

/-! A finite certificate beginning at a zero western half-row.
The left edge moves west by one each tick. Its first 31 bits are
independent of everything beyond them. -/
namespace Rule30.EdgeTrain
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
variable {x y : Row} {a i : Int} {z v n t k : Nat} {b : Bool}

def advance (z : Nat) := ((z <<< 2) ^^^ ((z <<< 1) ||| z))%2^31

def steps (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => advance (steps z t)

def edit (z k : Nat) (b : Bool) := if z.testBit k=b then z else z ^^^ 2^k

def put (x : Row) (a : Int) (b : Bool) : Row := fun i => if i=a then b else x i

def root (a : Int) (z : Nat) (tail : Row) : Row := fun i =>
  if i<a then false else if i<a+31 then z.testBit (i-a).toNat else tail i

structure Edge (x : Row) (a : Int) (z : Nat) : Prop where
  west : ∀i : Int,i<a → x i=false
  data : ∀j : Nat,j<31 → x (a+↑j)=z.testBit j

theorem start (a : Int) (z : Nat) (tail : Row) : Edge (root a z tail) a z := by
  constructor
  · intro i g;rw [root,if_pos g]
  intro j g
  rw [root,if_neg (by omega),if_pos (by omega),show (a+↑j-a).toNat=j by omega]

theorem Edge.forward (h : Edge x a z) : Edge (step x) (a-1) (advance z) := by
  constructor
  · intro i l
    rw [step,h.west _ (by omega),h.west _ (by omega),h.west _ (by omega)]
    rfl
  intro j l
  rw [step,localRule,advance,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    show a-1+↑j+1=a+↑j by omega,h.data _ l]
  by_cases g : 2≤j
  · rw [decide_eq_true g,Bool.true_and,decide_eq_true (by omega : j≥1),Bool.true_and,
      show a-1+↑j-1=a+↑(j-2:Nat) by omega,h.data _ (by omega),
      show a-1+↑j=a+↑(j-1:Nat) by omega,h.data _ (by omega)]
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl
  · rw [h.west _ (by omega),h.west _ (by omega)];rfl
  rw [h.west _ (by omega),show a-1+↑(1:Nat)=a+↑(0:Nat) by omega,h.data _ (by decide)]
  rfl

theorem Edge.after (h : Edge x a z) (t : Nat) :
    Edge (run x t) (a-↑t) (steps z t) := by
  induction t with
  | zero => rw [Int.natCast_zero,Int.sub_zero];exact h
  | succ t ih =>
    rw [run,steps,show a-↑(t+1:Nat)=a-↑t-1 by omega]
    exact ih.forward

theorem Edge.replace (h : Edge x a z) (k : Nat) (b : Bool) :
    Edge (put x (a+↑k) b) a (edit z k b) := by
  constructor
  · intro i d;rw [put,if_neg (by omega),h.west _ d]
  intro j l
  rw [put,h.data _ l,edit]
  by_cases g : k=j
  · subst k
    rw [if_pos rfl]
    split
    · exact Eq.symm (by assumption)
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl,Bool.xor_true]
    cases b <;> cases e : z.testBit j <;> simp_all
  rw [if_neg (by omega)]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false g,Bool.xor_false]

theorem steps_add (z n t : Nat) : steps z (n+t)=steps (steps z n) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [←Nat.add_assoc,steps,ih,steps]

theorem returns (h : steps z 8=z) (n : Nat) : steps z (8*n)=z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,steps_add,ih,h]

end Rule30.EdgeTrain
