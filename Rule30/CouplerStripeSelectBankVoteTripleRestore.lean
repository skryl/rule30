import Rule30.CouplerStripeSelectBankVoteTriplePort

/-! The gate ends after two ticks on a low second control and
four on a high one. Both control cells return literally unchanged
at the time selected by the guard. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

variable {x : Row} {i : Int} {c a b : Bool} {t : Nat}

theorem restored (g : Port x i c a b) :
    Pins (right x (Steps b)) i (target c a b) a b := by
  obtain ⟨u,v,m⟩ := widen g
  have l : Steps b≤4 := by cases b <;> decide
  have e := table c a b u v
  dsimp only at e
  obtain ⟨_,_,_,y,z,h⟩ := e
  have r := Select.sound m (Steps b) 0 (by omega)
  have s := Select.sound m (Steps b) 1 (by omega)
  have f := Select.sound m (Steps b) 2 (by omega)
  rw [show i-2+↑(0:Nat)=i-2 by omega] at r
  rw [show i-2+↑(1:Nat)=i-1 by omega] at s
  rw [show i-2+↑(2:Nat)=i by omega] at f
  exact ⟨r.trans y,s.trans z,f.trans h⟩

theorem guard (g : Port x i c a b) :
    right x 1 i=b ∧ right x 2 i=b ∧ (b=true → right x 3 i=false) := by
  obtain ⟨u,v,m⟩ := widen g
  have e := table c a b u v
  dsimp only at e
  obtain ⟨y,z,h,_⟩ := e
  have read (t : Nat) (l : t≤3) :
      right x t i=(Select.evolve (code c a b u v) t).testBit 2 := by
    have r := Select.sound m t 2 (by omega)
    rw [show i-2+↑(2:Nat)=i by omega] at r
    exact r
  exact ⟨(read 1 (by decide)).trans y,(read 2 (by decide)).trans z,
    fun r => (read 3 (by decide)).trans (h r)⟩

theorem second (g : Port (right x t) i c a b) :
    Flow.First x (i-1) (t+1) (2*b.toNat) := by
  obtain ⟨d,f,h⟩ := guard g
  rw [←Switch.Register.add] at d f h
  cases b
  · refine ⟨fun u e => False.elim (by simp at e),?_⟩
    rw [Int.sub_add_cancel]
    exact d
  refine ⟨?_,?_⟩
  · intro u e
    have l : u<2 := e
    rw [Int.sub_add_cancel]
    obtain rfl|rfl : u=0 ∨ u=1 := by omega
    · exact d
    exact f
  rw [Int.sub_add_cancel]
  exact h rfl

end Rule30.WriteChain.Select.Bank.Vote.Triple
