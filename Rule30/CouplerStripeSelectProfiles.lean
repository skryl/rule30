import Rule30.CouplerStripeSelectIdle

/-! After five ticks the incoming address at the edge of a
blank interval has only two possible phases. Both act in the same
way on all seven output cells. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 5000000
def move (v : Nat) := ((v <<< 2) ^^^ ((v <<< 1) ||| v))%2^7

def travel (v : Nat) : Nat → Nat
  | 0 => v
  | t+1 => move (travel v t)

def form (b : Bool) (v : Nat) :=
  if b then v==19 || v==123 else v==38 || v==118

theorem enter (v : Fin 128) (b : Bool) (l : v.val.testBit 0=b)
    (u : v.val.testBit 1=true) : form b (travel v.val 5)=true := by
  decide +revert +kernel

theorem next (v : Nat) (b : Bool) (h : form b v=true) : form b (move v)=true := by
  cases b <;> simp [form] at h <;> rcases h with a|a <;> rw [a] <;> decide

theorem settled (v : Fin 128) (b : Bool) (l : v.val.testBit 0=b)
    (u : v.val.testBit 1=true) (t : Nat) (p : 5≤t) : form b (travel v.val t)=true := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases a : t+1=5
    · rw [a];exact enter v b l u
    rw [travel]
    exact next _ _ (ih (by omega))

def meeting (r : Record) (v : Nat) := evolve (word r) 58 ||| (v <<< 12)

theorem check (r : Record) (b : Bool) (v : Fin 128) (h : form b v.val=true) :
    (evolve (meeting r v.val) 6)%2^7=output r b ∧
    (evolve (meeting r v.val) 1).testBit 10=(!b) ∧
    (evolve (meeting r v.val) 1).testBit 11=true := by
  cases r
  decide +revert +kernel

theorem verified (r : Record) (b : Bool) (v : Nat) (h : form b v=true) :
    (evolve (meeting r v) 6)%2^7=output r b ∧
    (evolve (meeting r v) 1).testBit 10=(!b) ∧
    (evolve (meeting r v) 1).testBit 11=true := by
  have w : v<128 := by
    cases b <;> simp [form] at h <;> omega
  exact check r b ⟨v,w⟩ h

end Rule30.WriteChain.Select
