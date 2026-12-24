import Rule30.CouplerStripeSelectTrailUse

/-! Every pair of successive writes uses the first P twice. Both outputs can be read at literal sites while the next address proceeds. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

theorem linked (z : List Bool) (xs : List Record) (r s : Record)
    (ys : List Record) (b : Bool) :
    let x := seed z (xs++r::s::ys) b
    let t := elapsed z xs (r::s::ys)
    let u := t+ticks z (s::ys)
    let v := u+ticks z ys
    let i := (↑(size z (s::ys)):Int)
    let j := (↑(size z ys):Int)
    let a := follow xs b
    let c := emit r a
    Action x t i (stage z (s::ys)) r a ∧
    Action x u j (stage z ys) s c ∧
    Tail (right x v) j c (left r a) ∧
    Mix (right x (v+1)) j c (left r a) (other s c) ∧
    (right x (v+1) (j+6) ^^ right x v (j+6))=(!right x u (i+2)) := by
  dsimp only
  let x := seed z (xs++r::s::ys) b
  let t := elapsed z xs (r::s::ys)
  have h := route z xs (r::s::ys) b (start z _ _)
  have a := h.1.ready.act
  have d : Chain (right x (t+ticks z (s::ys))) z (s::ys) (emit r (follow xs b)) := by
    rw [Switch.Register.add]
    exact h.1.step
  have e : port ↑(size z ys) (stage z ys)=↑(size z (s::ys)) := by
    rw [grow,Int.natCast_add,Int.natCast_mul]
    rfl
  have m := a.memory
  rw [←e] at m
  obtain ⟨f,g,k⟩ := useBoth d.ready m
  have w := (previous d.ready m).2
  rw [e] at w
  exact ⟨a,f,g,k,w⟩

theorem lastBit (z : List Bool) (xs : List Record) (r s : Record)
    (ys : List Record) (b : Bool) :
    let x := seed z (xs++r::s::ys) b
    let t := elapsed z xs (r::s::ys)+ticks z (s::ys)+ticks z ys
    let j := (↑(size z ys):Int)
    let a := follow xs b
    right x (t+1) (j+6)=(other s (emit r a) ^^ !(r.p ^^ a)) := by
  exact (linked z xs r s ys b).2.2.2.1.sum

end Rule30.WriteChain.Select.Trail
