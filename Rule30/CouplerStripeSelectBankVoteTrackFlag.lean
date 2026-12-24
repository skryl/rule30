import Rule30.CouplerStripeSelectBankVoteTrackClock

/-! One passive flag per occupied site suffices.
A flag moves one cell west if its pair stays high and
vanishes on the first miss. All tests are on raw Rule 30
cells at the current tick. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Both (x : Row) (t : Nat) (i : Int) := Rule30.run x t i=true ∧ Rule30.run x t (i+1)=true

inductive Flag (x : Row) : Nat → Int → Prop
  | start {s : Nat} (c : Clock x s) : Flag x s s
  | pass {t : Nat} {i : Int} (f : Flag x t i) (h : Both x t i) : Flag x (t+1) (i-1)

def Live (x : Row) (s u : Nat) :=
  Clock x s ∧ ∀v : Nat,v<u → Depth.waiting (right x s) v=true

variable {x : Row} {t s u : Nat} {i : Int}

theorem tick (x : Row) (t : Nat) (i : Int) :
    Flag x (t+1) i ↔ ((i=↑(t+1:Nat) ∧ Clock x (t+1)) ∨
      (Flag x t (i+1) ∧ Both x t (i+1))) := by
  constructor
  · intro f
    cases f with
    | start c => exact Or.inl ⟨rfl,c⟩
    | pass y g => rw [Int.sub_add_cancel];exact Or.inr ⟨y,g⟩
  rintro (⟨rfl,c⟩|⟨f,g⟩)
  · exact .start c
  have y := Flag.pass f g
  rw [Int.add_sub_cancel] at y
  exact y

theorem pair (x : Row) (s u : Nat) :
    Both x (s+u) (↑s-↑u) ↔ Depth.waiting (right x s) u=true := by
  rw [Both,Depth.waiting,Bool.and_eq_true,Depth.physical,Depth.physical,
    show (↑s:Int)+0-↑u=↑s-↑u by omega,show (↑s:Int)+1-↑u=↑s-↑u+1 by omega]

theorem fromFlag (f : Flag x t i) :
    ∃s u : Nat,t=s+u ∧ i=↑s-↑u ∧ Live x s u := by
  induction f with
  | @start s c => exact ⟨s,0,rfl,by omega,c,fun _ l => False.elim (by omega)⟩
  | @pass t i _ h ih =>
    obtain ⟨s,u,rfl,rfl,c,g⟩ := ih
    refine ⟨s,u+1,by omega,by omega,c,?_⟩
    intro v l
    by_cases b : v=u
    · rw [b];exact (pair ..).mp h
    exact g _ (by omega)

theorem toFlag (h : Live x s u) : Flag x (s+u) (↑s-↑u) := by
  induction u with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero,Nat.add_zero]
    exact .start h.1
  | succ u ih =>
    rw [show s+(u+1)=s+u+1 by omega,show (↑s:Int)-↑(u+1:Nat)=↑s-↑u-1 by omega]
    exact .pass (ih ⟨h.1,fun v l => h.2 _ (by omega)⟩) ((pair ..).mpr (h.2 _ (by omega)))

end Rule30.WriteChain.Select.Bank.Vote.Track
