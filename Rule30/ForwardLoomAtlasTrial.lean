import Rule30.ForwardLoomAtlasRow

/-! Causal tests at the instant an answer is first emitted. A one-cell
change reverses that answer at every later checkpoint and leaves every
older answer intact. No interventions are used by the row theorem. -/
namespace Rule30.ForwardLoom.Atlas
open Braid (edit)

def changeBit (x : Row) (j : Int) := edit x j (!x j)

theorem above (x : Row) (j : Int) (t : Nat) (k : Int) (h : j+↑t<k) :
    run (changeBit x j) t k=run x t k := by
  apply light_cone
  intro a l _
  rw [changeBit,edit,if_neg (by omega)]

theorem carry (x : Row) (j : Int) (t : Nat) :
    run (changeBit x j) t (j+↑t)=(!run x t (j+↑t)) := by
  induction t with
  | zero => simp [run,changeBit,edit]
  | succ t ih =>
    rw [run,run,step,step,show j+↑(t+1:Nat)-1=j+↑t by omega,ih,above _ _ _ _ (by omega),
      above _ _ _ _ (by omega)]
    simp [localRule]

def trial (x : Row) (i t k : Nat) :=
  run (changeBit (run x (stamp i)) (↑(stamp i)+ray i)) (t-stamp i) (↑t+ray k)

variable {k i n : Nat}

theorem reached (h : i≤n) (m : Nat) : stamp i≤time n m := by
  have := ordered h
  unfold time stamp
  omega

theorem causal (w : Nat → Bool) (h : i≤n) (m : Nat) :
    trial (finite w n) i (time n m) i=(!value w i) := by
  have l := reached h m
  rw [trial,show ↑(time n m)+ray i=↑(stamp i)+ray i+↑(time n m-stamp i:Nat) by omega,carry,
    ←run_add,Nat.add_sub_of_le l,show ↑(stamp i)+ray i+↑(time n m-stamp i:Nat)=
      ↑(time n m)+ray i by omega]
  exact congrArg Bool.not (bounded w h m)

theorem older (w : Nat → Bool) (f : k<i) (h : i≤n) (m : Nat) :
    trial (finite w n) i (time n m) k=value w k := by
  have l := reached h m
  have g := later f
  rw [trial,above _ _ _ _ (by unfold ray;omega),←run_add,Nat.add_sub_of_le l]
  exact bounded w (by omega) m

end Rule30.ForwardLoom.Atlas
