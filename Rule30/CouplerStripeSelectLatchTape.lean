import Rule30.CouplerStripeSelectLatchNext

/-! For any finite list, one instruction consumes 128 prepared cells and takes 66 ticks. Both state bits are independent of the prepared tape. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

abbrev State := Bool × Bool

def act (r : Op) (s : State) : State := (addr r s.1 s.2,value r s.1 s.2)

def result : List Op → State → State
  | [],s => s
  | r::rs,s => result rs (act r s)

def pos (i : Int) (xs : List Op) := i+128*↑xs.length

def tape (y : Row) (i : Int) : List Op → Row
  | [] => y
  | r::rs => build (tape y i rs) (pos i rs) r 0

def Has (x y : Row) (i : Int) (xs : List Op) (s : State) :=
  Inlet x (tape y i xs) (pos i xs) s.1 s.2

def input (u : Row) (j : Int) (s : State) : Row := fun k =>
  if k<0 then false else
  if k<j then u k else
  if k=j then s.1 else if k=j+1 then true else if k=j+2 ∨ k=j+3 then s.2 else false

def seed (y : Row) (i : Int) (xs : List Op) (s : State) :=
  input (tape y i xs) (pos i xs) s

theorem grow (i : Int) (r : Op) (xs : List Op) :
    pos i (r::xs)=port (pos i xs) 0 := by
  simp only [pos,List.length_cons,port,delay]
  omega

theorem initial (x : Row) (i : Int) (s : State) (l : 0≤i) : Inlet (input x i s) x i s.1 s.2 := by
  constructor
  · intro k a b
    rw [input,if_neg (by omega),if_pos b]
  apply starter
  · rw [input,if_neg (by omega),if_neg (by omega),if_pos rfl]
  · rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  · rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (Or.inl rfl)]
  · rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (Or.inr rfl)]
  rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]

theorem loaded (y : Row) (i : Int) (xs : List Op) (s : State) (l : 0≤i) :
    Has (seed y i xs s) y i xs s :=
  initial _ _ _ (by unfold pos;omega)

theorem finite (y : Row) (i : Int) (xs : List Op) (s : State) (k : Int)
    (h : k<0 ∨ pos i xs+3<k) : seed y i xs s k=false := by
  unfold seed input
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem only (y : Row) (i : Int) (xs : List Op) (p : Bool) (k : Int) (l : 0≤i) :
    (seed y i xs (false,p) k ^^ seed y i xs (true,p) k)=decide (k=pos i xs) := by
  have e : 0≤pos i xs := by unfold pos;omega
  unfold seed input
  split
  · rw [decide_eq_false (by omega)];rfl
  split
  · rw [Bool.xor_self,decide_eq_false (by omega)]
  split
  · rw [decide_eq_true (by omega)];rfl
  dsimp only
  rw [Bool.xor_self,decide_eq_false (by assumption)]

end Rule30.WriteChain.Select.Latch
