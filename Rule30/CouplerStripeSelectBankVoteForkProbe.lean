import Rule30.CouplerStripeSelectBankVoteForkPath

/-! A literal input at the greater depth is invisible to the
depth-nine payload. At its own depth the initial input affects
every tick of the slot, including both read and write frames. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Fork
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem nearData {k : Nat} (l : 5≤k) (v : Bool) (t : Nat) :
    Depth.data (right (row k true v) t) 4=Depth.data (right (row k true false) t) 4 :=
  (unaffected k true v).after t _ (by unfold Depth.slot;omega)

theorem farData (k : Nat) (v : Bool) (t : Nat) :
    Depth.data (right (row k false v) t) k=(Depth.data (right (row k false false) t) k ^^ v) := by
  rw [original,left]
  exact Depth.line true k v t

theorem command {k : Nat} (l : 5≤k) (v : Bool) (n : Nat) :
    Flow.Link (row k true v) (ask n) 4 true true := by
  have h := ready l true v
  refine ⟨near h n,?_,live (i:=Depth.slot 4) l true v (by decide) _⟩
  rw [Flow.initial,flip h,Bool.xor_true]

theorem nearUnchanged {k : Nat} (l : 5≤k) (v : Bool) (n : Nat) :
    let t := Flow.begin (ask n) 4 true
    Flow.output (row k true v) 31 (Depth.slot 4) t 0=
      Flow.output (row k true false) 31 (Depth.slot 4) t 0 := by
  dsimp only
  rw [(command l v n).reply,(command l false n).reply,nearData l]

end Rule30.WriteChain.Select.Bank.Vote.Fork
