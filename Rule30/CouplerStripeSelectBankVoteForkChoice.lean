import Rule30.CouplerStripeSelectBankVoteForkProbe

/-! The chosen bit steers a real later timing decision.
The distant input changes that decision after the deep read.
After the near read the same input cannot change it. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def nextWait (x : Row) (s k : Nat) (a : Bool) :=
  Flow.pause x 31 (Depth.slot k) (Flow.begin s k a) 1

def answer (x : Row) (s k : Nat) (a : Bool) :=
  Flow.output x 31 (Depth.slot k) (Flow.begin s k a) 0

theorem nearSame {k : Nat} (l : 5≤k) (s : Nat) :
    nextWait (row k true true) s 4 true=nextWait (row k true false) s 4 true :=
  Flow.equalPause (unaffected k true true) _ _ _ (by unfold Depth.slot Flow.site;omega)

theorem farDiff (k s : Nat) (a : Bool) :
    nextWait (row k false true) s k a=0 ↔ nextWait (row k false false) s k a≠0 := by
  rw [original,left]
  have h : Shared (Flow.site (Depth.slot k) 0+1) (Depth.load true k true)
      (Depth.base true) := by simpa [Flow.site] using Depth.preserved true k true
  have e : Depth.load true k true (Flow.site (Depth.slot k) 0)=
      (!Depth.base true (Flow.site (Depth.slot k) 0)) := by
    rw [Flow.site,Int.natCast_zero,Int.sub_zero,Depth.load,if_pos rfl,
      Depth.origin _ _ (Flow.negative _)]
    rfl
  exact Flow.opposite (Flow.beacon true) (by have := Flow.negative k;omega) h e _

theorem farReply (k s : Nat) (a : Bool)
    (h : ∀v,Flow.Link (row k false v) s k true a) :
    answer (row k false true) s k a=(!answer (row k false false) s k a) := by
  rw [answer,answer,(h true).reply,(h false).reply,farData]
  simp

end Rule30.WriteChain.Select.Bank.Vote.Fork
