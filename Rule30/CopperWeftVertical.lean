import Rule30.CopperWeftPulse

/-! The two samples come from one continuously observed site on the disjoint Lace installation. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open ForwardLoom.Bobbin.Fifo hiding State

theorem monitor (u : Lace.Pairs) :
    let x := pick (digits u)
    (Depth.stops (Lace.start u) ↔ detects x) ∧
    (Depth.stops (Lace.start u) → onset x (date (2*u.length)+15)) ∧
    (¬Depth.stops (Lace.start u) → ¬detects x) := by
  have g := vertical (commands u) .first
  rw [width] at g
  dsimp only
  rw [masks,install,←accepted]
  refine ⟨⟨fun a => ⟨_,(g.1 a).1⟩,?_⟩,g⟩
  exact fun r => Classical.byContradiction fun e => g.2 e r

end Rule30.Copper.Weft
