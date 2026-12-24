import Rule30.CouplerStripeSelectMailboxSlot

/-! The four bits cross only blanks before scan k. No earlier scan sees any high in the four-site window. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {x : Row} {a b : Bool} {k : Nat} {v : Data}

theorem clear (h : incoming x a b k v) (j : Int) (l : front k<j) (r : j<0) :
    x j=false :=
  (h.2 j l).trans (Logic.blank a b j (Or.inl r))

theorem width (v : Data) : packet v<2^4 := by cases v;decide +revert

theorem coast (h : incoming x a b k v) :
    Match x (front k-3) (packet v) (4+2*scan k) := by
  intro i l
  by_cases q : i<4
  · exact h.1 i q
  have z := width v
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z
    (Nat.pow_le_pow_right (by decide) (show 4≤i by omega)))]
  exact clear h _ (by omega) (by unfold front;unfold scan at l;omega)

theorem approach (h : incoming x a b k v) (i : Nat) (l : i<4) :
    right x (scan k) (front k-3+↑i)=(step (packet v)).testBit i := by
  rw [sound (coast h) _ i (by omega),trace]

def quiet (x : Row) (n : Nat) : Prop :=
  ∀i : Fin 4,ray x (scan n) (-6+↑i.val)=false

theorem hit (h : incoming x a b k v) : ¬quiet x k := by
  intro e
  apply occupied v
  intro i
  rw [←approach h _ i.isLt,Switch.Register.west,
    show front k-3+↑i.val+2*↑(scan k)= -6+↑i.val by unfold front scan;omega]
  exact e i

theorem before (h : incoming x a b k v) {n : Nat} (l : n<k) : quiet x n := by
  intro i
  rw [←show front n-3+↑i.val+2*↑(scan n)= -6+↑i.val by unfold front scan;omega,
    ←Switch.Register.west]
  have q : Shared (front k+1) x (Logic.seed a b) :=
    fun j m => h.2 j (by omega)
  rw [q.after _ _ (by unfold front;omega),Switch.Register.west,Logic.seed,
    Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.physical,
    Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.tape,if_pos (by unfold front scan;omega)]

end Rule30.WriteChain.Select.Mailbox
