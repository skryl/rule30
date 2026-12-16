import Rule30.ForwardLoomBobbinReleaseCard
import Rule30.ForwardLoomBobbinRotorEnd

/-! A release pulse on each side of the program changes its reading
cursor. The complete FIFO, including both pulses, reaches a fixed
point or two-cycle in at most twelve turns. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Release
set_option Elab.async false

def triggered (g : Gate) (a b : Bool) : State :=
  ⟨0,[3] ++ card g false a b ++ [3,3,3,3]⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 8000000 in
theorem check (g : Gate) (a b : Bool) :
    let s := turns (triggered g a b) 12
    turns s 2=s ∧ (s.ones=[] ↔ verdict g a b=true) := by
  have h : ∀i x y, let s := Chain.advance (triggered i x y) 12
      Chain.advance s 2=s ∧ (s.ones=[] ↔ verdict i x y=true) := by decide +kernel
  simp only [Chain.advance.eq] at h
  exact h g a b

theorem fixed (s : State) (v : Bool) (h : turns s 2=s ∧ (s.ones=[] ↔ v=true)) :
    drains s ↔ v=true := by
  rw [←h.2]
  constructor
  · intro a
    exact Classical.byContradiction fun ne => Rotor.stable h.1 ne a
  exact fun a => ⟨0,a⟩

theorem result (g : Gate) (a b : Bool) :
    drains (triggered g a b) ↔ verdict g a b=true :=
  (Depth.drop _ 12).trans (fixed _ _ (check g a b))

end Rule30.ForwardLoom.Bobbin.Fifo.Release
