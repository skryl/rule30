import Rule30.GridRevisitOdometerGate
import Rule30.HiddenTileRelay

/-! The alternative 197-prefix Relay pulse drives the identical gate.
No unverified eastern suffix assumption is needed. -/
namespace Rule30.Grid.Revisit.Meter
open HiddenTile

set_option maxHeartbeats 12000000 in
private theorem input : ∀i : Fin Relay.seam.count,
    let v := (Relay.seam.width i,Relay.seam.value i)
    let p := Turn.path v 9
    Turn.head 9 v=true ∧ 2≤p.1 ∧ p.2%4=0 := by decide +kernel

theorem relay {x : Row} (h : Relay.seam.On x 0) : Opening x true := by
  obtain ⟨i,l,q⟩ := h
  have u := input ⟨i,l⟩
  have p : Turn.Present x 0 0 (Relay.seam.width i,Relay.seam.value i) := q
  have g := Turn.header p u.1 rfl
  exact ⟨fun t l => g.1 t (by omega) l,Strip.trim (Turn.pathStep p 9) u.2.1 u.2.2⟩

end Rule30.Grid.Revisit.Meter
