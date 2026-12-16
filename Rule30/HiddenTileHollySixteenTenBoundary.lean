import Rule30.HiddenTileHollySixteenTenChart

/-! The two western traces of all ten cases are identical before the finish. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten
open Rule30.Packet (evolve)
open Rotor.Front.Pair.Compass (bit)

set_option maxHeartbeats 100000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem same : ∀t : Fin 135,∀r : Fin 2,(evolve calm t.val).testBit (1006+r.val)=
    bit (93+11*t.val+r.val) := by decide +kernel

theorem before : ∀t : Fin 135,∀r : Fin 2,(evolve calm t.val).testBit r.val=
    (clock t.val).testBit r.val := by decide +kernel

private theorem proof0 : ∀u : Fin 804,u.val<duration 0 → ∀r : Fin 2,
    (evolve (jam 0) u.val).testBit r.val=(clock (waitFor 0+u.val)).testBit r.val := by
  decide +kernel

private theorem proof1 : ∀u : Fin 804,u.val<duration 1 → ∀r : Fin 2,
    (evolve (jam 1) u.val).testBit r.val=(clock (waitFor 1+u.val)).testBit r.val := by
  decide +kernel

private theorem proof2 : ∀u : Fin 804,u.val<duration 2 → ∀r : Fin 2,
    (evolve (jam 2) u.val).testBit r.val=(clock (waitFor 2+u.val)).testBit r.val := by
  decide +kernel

private theorem proof3 : ∀u : Fin 804,u.val<duration 3 → ∀r : Fin 2,
    (evolve (jam 3) u.val).testBit r.val=(clock (waitFor 3+u.val)).testBit r.val := by
  decide +kernel

private theorem proof4 : ∀u : Fin 804,u.val<duration 4 → ∀r : Fin 2,
    (evolve (jam 4) u.val).testBit r.val=(clock (waitFor 4+u.val)).testBit r.val := by
  decide +kernel

private theorem proof5 : ∀u : Fin 804,u.val<duration 5 → ∀r : Fin 2,
    (evolve (jam 5) u.val).testBit r.val=(clock (waitFor 5+u.val)).testBit r.val := by
  decide +kernel

private theorem proof6 : ∀u : Fin 804,u.val<duration 6 → ∀r : Fin 2,
    (evolve (jam 6) u.val).testBit r.val=(clock (waitFor 6+u.val)).testBit r.val := by
  decide +kernel

private theorem proof7 : ∀u : Fin 804,u.val<duration 7 → ∀r : Fin 2,
    (evolve (jam 7) u.val).testBit r.val=(clock (waitFor 7+u.val)).testBit r.val := by
  decide +kernel

private theorem proof8 : ∀u : Fin 804,u.val<duration 8 → ∀r : Fin 2,
    (evolve (jam 8) u.val).testBit r.val=(clock (waitFor 8+u.val)).testBit r.val := by
  decide +kernel

private theorem proof9 : ∀u : Fin 804,u.val<duration 9 → ∀r : Fin 2,
    (evolve (jam 9) u.val).testBit r.val=(clock (waitFor 9+u.val)).testBit r.val := by
  decide +kernel

theorem boundary : ∀i : State,∀u : Fin 804,u.val<duration i → ∀r : Fin 2,
    (evolve (jam i) u.val).testBit r.val=(clock (waitFor i+u.val)).testBit r.val := by
  intro i
  rcases i with ⟨i,h⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact proof0
  · exact proof1
  · exact proof2
  · exact proof3
  · exact proof4
  · exact proof5
  · exact proof6
  · exact proof7
  · exact proof8
  · exact proof9

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten
