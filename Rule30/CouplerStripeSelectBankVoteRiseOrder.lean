import Rule30.CouplerStripeSelectBankVoteRiseRank

/-! At the next doubled launch the old marker has
cleared. Only the odd member of a marker pair can be followed
by another access to the same slot. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {m k n j : Nat} {a b : Bool}

theorem earlier (h : At m k a) (f : At (m+1) j b) :
    Depth.spot j b<Depth.spot k a := by
  have e := (Depth.prefixCycle h.2).double
  have q : Depth.period (m+4)*2=pulse (m+1) := by rw [twice,Nat.mul_two];rfl
  rw [q] at e
  have y : right (Depth.base true) (pulse (m+1)) (Depth.spot j b)=true := f.2.mark
  have l := Depth.nearSpot j b
  have v := f.1
  by_cases z : Depth.spot j b<Depth.spot k a
  · exact z
  rw [e _ (by omega),Depth.origin _ _ (by omega)] at y
  contradiction

theorem order (h : At m k a) (f : At (m+1) j b) :
    k<j ∨ (k=j ∧ a=true ∧ b=false) := by
  have z := earlier h f
  cases a <;> cases b <;> simp [Depth.spot] at * <;> omega

theorem advances {r : Nat} {c : Bool}
    (h : At m k a) (f : At (m+1) j b) (g : At (m+2) r c) : k<r := by
  rcases order h f with v|⟨d,y,w⟩
  · rcases order f g with u|⟨e,z,t⟩ <;> omega
  rcases order f g with u|⟨e,z,t⟩
  · omega
  rw [w] at z
  contradiction

def Open (x : Row) (m k : Nat) :=
  Shared (Depth.slot k+1) (right x (pulse (m+1))) (Depth.base true)

theorem cleared (g : At (m+1) j b) (l : k<j)
    (f : Patch x k n) : Open x m k := by
  have e := Depth.marked true (m+1+4)
  have u := Depth.halfLine g.2 (fun i l => e i (by omega))
  have c := Depth.nearSpot j b
  intro i y
  exact ((Flow.outside f).after (pulse (m+1)) i y).trans
    (u _ (by unfold Depth.slot at y;omega))

end Rule30.WriteChain.Select.Bank.Vote.Rise
