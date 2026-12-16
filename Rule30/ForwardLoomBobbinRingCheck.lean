import Rule30.ForwardLoomBobbinRingCard
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

theorem checked (i : Index) (c : Pair) : card i c=true := by
  have f : ∀j:Index, j=0∨j=1∨j=2∨j=3 := by decide
  rcases c with ⟨a,b⟩
  rcases f i with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
