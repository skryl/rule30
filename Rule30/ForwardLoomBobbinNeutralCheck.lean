import Rule30.ForwardLoomBobbinNeutral

/-! Check all 2,462 cuts of the four plates, including both endpoints.
The ten successive positions change with the plate and with the
chosen prefix, even while the inserted region preserves them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000

theorem plates (i : Index) : check thin (route i 10) (row i)=true := by
  have f : ∀j : Index,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases f i with rfl|rfl|rfl|rfl <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Neutral
