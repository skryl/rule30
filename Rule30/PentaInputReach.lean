import Rule30.PentaDifferenceCode

/-! The easternmost certified bit in a middle crossing never
exceeds the initial edge plus 30 in laboratory coordinates. -/
namespace Rule30.Penta.Slant.Difference.Input
open HiddenTile.Pace HiddenTile.Pace.Piece
set_option Elab.async false
set_option maxHeartbeats 20000000 in
theorem reach : ∀ t : Fin 69, ∀ k : Fin (table middle t.val).count,
    (table middle t.val).width k.val+t.val≤109 := by decide +kernel

end Rule30.Penta.Slant.Difference.Input
