import Rule30.ForwardLoomBobbinCounterCard

/-! The neighboring bits for *all* replacement pairs are computed
on the unedited next plate. Each extra operand adds five bits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
open Ring (Pair)

theorem checked (i : Index) (c : Pair) :
    spot i c false (low i) (data i c).2=true ∧
    spot i c true (high i) (data i c).1=true ∧
    amount i c false (low i)+5≤low (i+1) ∧
    low (i+1)+6≤amount i c true (high i) ∧
    amount i c true (high i)+10≤high (i+1) ∧
    (∀v,spot (i+1) c false (lowPos i c v) (!v)=true) ∧
    (∀u v,spot (i+1) c true (highPos i c u v) (Bool.xor u v)=true) := by
  have f : ∀j : Index, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases c with ⟨a,b⟩
  rcases f i with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
