import Rule30.CouplerStripeSelectBankVoteTripleResult

/-! Two optional literal inputs extend the original finite
seed. One is at depth seven. The other lies at the aligned payload
of a selected deeper record. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def row (k : Nat) (c v : Bool) : Row := fun i =>
  if i=Depth.slot k then v else Triple.seed c false true i

def Ready (x : Row) (c : Bool) := Triple.Packed x (Triple.slate c false true)

variable {k : Nat} {c v : Bool}

theorem layout (k : Nat) (c v : Bool) (i : Int) :
    row k c v i=(if i=Depth.slot k then v else if i= -7 then c else Depth.base true i) := by
  rw [row,Triple.row]
  split
  · rfl
  by_cases e : i= -7
  · subst i;cases c <;> rfl
  rw [if_neg e,if_neg e]
  split
  · rw [Depth.origin _ _ (by omega)];rfl
  split
  · rw [Depth.origin _ _ (by omega)];rfl
  rfl

theorem left (k : Nat) (v : Bool) : row k false v=Depth.load true k v := by
  funext i
  rw [row,Triple.included,Depth.load]

theorem original (k : Nat) : row k false false=Depth.base true := by
  rw [left,Depth.plain]

theorem fixed (l : 5≤k) (c : Bool) : row k c false=Triple.seed c false true := by
  funext i
  rw [row]
  split
  · rename_i e
    rw [e,Triple.seed]
    rw [if_neg (by unfold Depth.slot;omega)]
  rfl

theorem ready (l : 5≤k) (c v : Bool) : Ready (row k c v) c := by
  intro i
  rw [row,if_neg (by unfold Depth.slot;omega)]
  exact Triple.initial c false true i

theorem finite (l : 5≤k) (c v : Bool) :
    Flow.Patch (row k c v) (Depth.base true) (-5) (2*k-3) := by
  intro i h
  unfold Flow.site at h
  rw [layout,if_neg (by unfold Depth.slot;omega),if_neg (by omega)]

theorem unaffected (k : Nat) (c v : Bool) :
    Shared (Depth.slot k+1) (row k c v) (row k c false) := by
  intro i l
  rw [row,row,if_neg (by omega),if_neg (by omega)]

end Rule30.WriteChain.Select.Bank.Vote.Fork
