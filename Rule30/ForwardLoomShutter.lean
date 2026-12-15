import Rule30.QuickLibrarySteerBack

/-!
Two independent counters. A word approaching from the west deploys
an eastbound shield. A bit from the east approaches a fixed station.
Before either arrives, the two actual gaps shrink by one each tick.
-/
namespace Rule30.ForwardLoom.Shutter
open Quick.Seven.Library.Steer

def off : Row := fun _ => false

def goal : Row := fun i =>
  if i< -31 then wall (-31) i else (body true).testBit (i+31).toNat

/-- The western preparation depends on its own delay alone. -/
def west : Nat → Row
  | 0 => goal
  | t+1 => Back.predecessor off (west t) (-↑t)

theorem ready : Present (west 0) (-31) true := by
  constructor
  · intro i hi
    rw [west,goal,if_pos hi]
  intro i _
  rw [west,goal,if_neg (by omega),show (-31+↑i+31:Int).toNat=i by omega]

theorem gap (t : Nat) (i : Int) (hi : -↑t<i) : west t i=false := by
  cases t with
  | zero =>
    rw [west,goal,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : body true<2^32)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
  | succ t =>
    rw [west,Back.predecessor,if_pos (by omega)]
    rfl

theorem tick (t : Nat) : step (west (t+1))=west t := by
  rw [west]
  exact Back.forward (fun i hi => gap t i hi)

theorem lead (t : Nat) : west t (-↑t)=true := by
  induction t with
  | zero => decide
  | succ t ih =>
    have e := congrFun (tick t) (-↑t)
    rw [step,localRule,gap _ (-↑t) (by omega),gap _ (-↑t+1) (by omega),ih,
      Bool.false_or,Bool.xor_false,show -↑t-1= -↑(t+1:Nat) by omega] at e
    exact e

theorem exterior (t : Nat) (i : Int) (hi : i< -31-42*↑t) :
    west t i=wall (-31-25*↑t) i := by
  induction t generalizing i with
  | zero =>
    rw [west,goal,if_pos (by omega)]
    simp
  | succ t ih =>
    have e : ∀ j : Int, j<(-31-42*↑t:Int) → step (west (t+1)) j=wall (-31-25*↑t) j := by
      rw [tick]
      exact ih
    rw [Back.synchronized e i (by omega),
      show -31-25*↑t-25= -31-25*↑(t+1:Nat) by omega]

/-- All cells beyond the eastern one are free. -/
structure Waiting (x : Row) (u v : Nat) : Prop where
  lower : ∀ i<(v:Int), x i=west u i
  bit : x v=true

variable {x : Row} {u v : Nat}

theorem Waiting.fronts (h : Waiting x u v) (pos : 0<u+v) :
    x (-↑u)=true ∧ (∀ i : Int, -↑u<i → i<↑v → x i=false) ∧ x v=true := by
  refine ⟨?_,?_,h.bit⟩
  · rw [h.lower _ (by omega),lead]
  intro i a b
  rw [h.lower _ b,gap _ _ a]

theorem Waiting.next (h : Waiting x (u+1) (v+1)) (sep : 0<u+v) :
    Waiting (step x) u v := by
  constructor
  · intro i hi
    rw [←tick,step,step,h.lower _ (by omega),h.lower _ (by omega),h.lower _ (by omega)]
  rw [step,localRule,show (↑v:Int)+1=↑(v+1:Nat) by omega,h.bit,
    Bool.or_true,h.lower _ (by omega),gap _ _ (by omega)]
  rfl

theorem Waiting.advance (h : Waiting x u v) (t : Nat) (a : t≤u) (b : t≤v)
    (s : 2*t<u+v) : Waiting (run x t) (u-t) (v-t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have q := ih (by omega) (by omega) (by omega)
    rw [show u-t=u-(t+1)+1 by omega,show v-t=v-(t+1)+1 by omega] at q
    exact q.next (by omega)

theorem Waiting.close (h : Waiting x 0 v) (pos : 0<v) :
    Present x (-31) true := by
  constructor
  · intro i hi
    rw [h.lower i (by omega),ready.below i hi]
  intro i hi
  rw [h.lower _ (by dsimp [width] at hi;omega)]
  exact ready.window i hi

end Rule30.ForwardLoom.Shutter
