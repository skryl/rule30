import Rule30.CouplerStripeSelectBankVoteBounceLaunch

/-! The thinned flags have exactly the original
one-tick movement rule. Only the launch condition changes.
The shuttle is the only extra timing state. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Flag (x : Row) (t : Nat) (i : Int) :=
  ∃s u : Nat,t=s+u ∧ i=↑s-↑u ∧ Emit x s ∧ Track.Live x s u

variable {x : Row} {s t u k : Nat} {i : Int} {a : Bool}

theorem all (h : Flag x t i) : Track.Flag x t i := by
  obtain ⟨s,u,rfl,rfl,_,f⟩ := h
  exact Track.toFlag f

theorem launch (h : Emit x t) : Flag x t t :=
  ⟨t,0,rfl,by omega,h,clock h,fun _ u => False.elim (by omega)⟩

theorem pass (h : Flag x t i) (v : Track.Both x t i) : Flag x (t+1) (i-1) := by
  obtain ⟨s,u,rfl,rfl,e,c,f⟩ := h
  refine ⟨s,u+1,by omega,by omega,e,c,?_⟩
  intro j l
  by_cases r : j=u
  · rw [r]
    exact (Track.pair ..).mp v
  exact f _ (by omega)

theorem stepFlag (x : Row) (t : Nat) (i : Int) :
    Flag x (t+1) i ↔ ((i=↑(t+1:Nat) ∧ Emit x (t+1)) ∨
      (Flag x t (i+1) ∧ Track.Both x t (i+1))) := by
  constructor
  · rintro ⟨s,u,y,z,e,c,f⟩
    cases u with
    | zero =>
      exact Or.inl ⟨by omega,by rw [show t+1=s by omega];exact e⟩
    | succ u =>
      have l : t=s+u := by omega
      have r : i+1=↑s-↑u := by omega
      refine Or.inr ⟨⟨s,u,l,r,e,c,fun _ q => f _ (by omega)⟩,?_⟩
      rw [l,r,Track.pair]
      exact f _ (by omega)
  rintro (⟨rfl,c⟩|⟨f,g⟩)
  · exact launch c
  have y := pass f g
  rw [Int.add_sub_cancel] at y
  exact y

def Meet (x : Row) (k : Nat) (a : Bool) (t : Nat) :=
  let i := Track.post k a t-↑a.toNat
  Flag x t i ∧ (Track.Both x t i ∨ (a=true ∧ Rule30.run x t (i+1)=true))

theorem witness (h : Meet x k a t) : Track.Meets x k a t := ⟨all h.1,h.2⟩

theorem received (h : Emit x s) (f : Track.Meets x k a (s+k)) : Meet x k a (s+k) := by
  have g := ((Track.collision ..).mp f).1
  exact ⟨⟨s,k,rfl,by unfold Track.post Depth.spot;omega,h,g⟩,f.2⟩

end Rule30.WriteChain.Select.Bank.Vote.Bounce
