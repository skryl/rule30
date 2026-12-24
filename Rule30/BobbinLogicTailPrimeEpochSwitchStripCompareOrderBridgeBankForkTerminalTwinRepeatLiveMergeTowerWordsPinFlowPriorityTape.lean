import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityRead

/-! The initial record array. Empty slots are eight blank
cells. An occupied slot ends in its payload and a literal one.
No future clock or memory values are needed by this encoder. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
open Carrier (ray)

abbrev Tape := Nat → Option Bool

def field (w : Tape) (n : Nat) :=
  match w (n/8) with
  | none => false
  | some b => decide (n%8=0) || (decide (n%8=1) && b)

def prepare (v : Bool) (w : Tape) (y : Row) : Row := fun i =>
  if i<0 then field w (-1-i).toNat else idle v y i

def row (v : Bool) (w : Tape) := prepare v w (fun _ => false)

def First (w : Tape) (k : Nat) (b : Bool) :=
  w k=some b ∧ ∀j : Nat,j<k → w j=none

theorem raw (v : Bool) (w : Tape) (y : Row) (k : Nat) :
    prepare v w y (upper k)=(w k).isSome ∧
    prepare v w y (upper k-1)=(w k).getD false := by
  rw [prepare,prepare,if_pos (by unfold upper;omega),if_pos (by unfold upper;omega),
    field,field,show (-1-upper k).toNat=8*k by unfold upper;omega,
    show (-1-(upper k-1)).toNat=8*k+1 by unfold upper;omega,
    show 8*k/8=k by omega,show (8*k+1)/8=k by omega,
    show 8*k%8=0 by omega,show (8*k+1)%8=1 by omega]
  cases w k <;> simp

theorem old (v : Bool) (w : Tape) (y : Row) : prepare v w y 8=v :=
  (west v y 8 (by decide)).trans (Fanout.one v)

theorem fixed (v : Bool) (w : Tape) (i : Int) (n : Nat)
    (f : ∀k : Nat,n≤k → w k=none) (e : i< -8*↑n ∨ 9<i) :
    row v w i=false := by
  rcases e with e|e
  · rw [row,prepare,if_pos (by omega),field,f _ (by omega)]
  rw [row,prepare,if_neg (by omega),idle,if_neg (by omega),if_neg (by omega)]

theorem launch {w : Tape} {k : Nat} {b : Bool} (e : First w k b) (v : Bool) (y : Row) :
    Waiting (prepare v w y) v y k b := by
  have h := raw v w y k
  rw [e.1] at h
  refine ⟨h.1,h.2,?_⟩
  intro i l
  rw [prepare]
  split
  next a =>
    rw [field,e.2 _ (by unfold upper at l;omega),west _ _ _ (by omega),
      Fanout.blank _ _ (Or.inl a)]
  rfl

theorem empty (w : Tape) (e : ∀j : Nat,w j=none) (v : Bool) (y : Row) :
    prepare v w y=idle v y := by
  funext i
  rw [prepare]
  split
  next a =>
    rw [field,e,west _ _ _ (by omega),Fanout.blank _ _ (Or.inl a)]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority
