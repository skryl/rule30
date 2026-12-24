import Rule30.CouplerStripeSelectAct

/-! The address for the second write is a physical site of
the first result. Earlier command histories may be arbitrary. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)

theorem handoff (z : List Bool) (xs : List Record) (r s : Record)
    (ys : List Record) (b : Bool) :
    let x := seed z (xs++r::s::ys) b
    let t := elapsed z xs (r::s::ys)
    let u := t+ticks z (s::ys)
    let i := (↑(size z (s::ys)):Int)
    let j := (↑(size z ys):Int)
    let a := follow xs b
    Action x t i (stage z (s::ys)) r a ∧
    (r.fresh=true → right x u i=right x u (if a then i+2 else i+5)) ∧
    i=port j (stage z ys) ∧
    Action x u j (stage z ys) s (right x u i) ∧
    same (right x u) x (size z (s::ys)) := by
  dsimp only
  let x := seed z (xs++r::s::ys) b
  let t := elapsed z xs (r::s::ys)
  have h := route z xs (r::s::ys) b (start z _ _)
  have a := h.1.ready.act
  have c : Chain (right x (t+ticks z (s::ys))) z (s::ys) (emit r (follow xs b)) := by
    rw [Switch.Register.add]
    exact h.1.step
  refine ⟨a,a.reuse,?_,?_,?_⟩
  · rw [grow,Int.natCast_add,Int.natCast_mul]
    rfl
  · rw [c.command.1]
    exact c.ready.act
  intro j l
  rw [Switch.Register.add,h.1.remaining j l,h.2 j (by rw [grow];omega)]

theorem rewrite (z : List Bool) (xs : List Record) (r s : Record)
    (ys : List Record) (b : Bool) (h : r.fresh=true) :
    let x := seed z (xs++r::s::ys) b
    let t := elapsed z xs (r::s::ys)+ticks z (s::ys)
    let u := t+ticks z ys
    let j := (↑(size z ys):Int)
    let i := (↑(size z (s::ys)):Int)
    let k := if follow xs b then i+2 else i+5
    (right x u (j+2) ^^ right x t (j+2))=right x t k ∧
    (right x u (j+5) ^^ right x t (j+5))=(!right x t k) := by
  dsimp only
  obtain ⟨_,e,_,a,_⟩ := handoff z xs r s ys b
  rw [←e h]
  exact a.changes

end Rule30.WriteChain.Select
