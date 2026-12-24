import Rule30.CouplerStripeRiseOffsetShift

/-! For a seed with a leftmost high, a positive advance cannot reset
the original finite row. The only aligned inputs are actual forward
frames of that row, with the corresponding delay in the dates. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {a b : Nat}

theorem aligned (p : Pivot.Enabled x) :
    Aligned x a b ↔ a≤b ∧ x=frame (Depth.base true) (b-a) := by
  constructor
  · intro e
    obtain ⟨i,h⟩ := p.edge
    have f : x 0=true := (fixed p 0 (by decide)).trans (Flow.startEdge true).1
    have w : i≤0 := by
      by_cases l : 0<i
      · have := h.2 _ l
        rw [f] at this
        contradiction
      omega
    have d : Flow.Edge (frame x a) (i-2*↑(tick a)) := western h _
    have v : Flow.Edge (frame (Depth.base true) b) (0-2*↑(tick b)) :=
      western (Flow.startEdge true) _
    unfold Aligned at e
    rw [e] at d
    have l : a≤b := by
      by_cases z : b<a
      · have k : i-2*↑(tick a)<0-2*↑(tick b) := by unfold tick;omega
        have r := v.2 _ k
        rw [d.1] at r
        contradiction
      omega
    refine ⟨l,?_⟩
    apply inject p (shifted Pivot.original (b-a)) (a:=a)
    change frame x a=frame (frame (Depth.base true) (b-a)) a
    rw [add,Nat.sub_add_cancel l,e]
  rintro ⟨l,rfl⟩
  unfold Aligned
  rw [add,Nat.sub_add_cancel l]

theorem originalOnly (p : Pivot.Enabled x) : Aligned x 0 0 ↔ x=Depth.base true := by
  rw [aligned p]
  simp [frame,tick]

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
