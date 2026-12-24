import Rule30.CouplerStripeSelectMode

/-! The later write itself changes when the single mode cell
changes. All dates, data addresses and original operands agree. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)

theorem timing (z : List Bool) (xs ys : List Record) (r s : Record) :
    elapsed z xs (r::ys)=elapsed z xs (s::ys) := by
  have a := total z xs (r::ys)
  have c := total z xs (s::ys)
  rw [modeSize z xs ys r s,show size z (r::ys)=size z (s::ys) by rw [grow,grow]] at a
  omega

theorem nextAction (z : List Bool) (xs : List Record) (p q f : Bool)
    (s : Record) (ys : List Record) (b : Bool) :
    let x := seed z (xs++mode p q f::s::ys) b
    let t := elapsed z xs (mode p q false::s::ys)+ticks z (s::ys)
    let a := if follow xs b then p else q
    Action x t ↑(size z ys) (stage z ys) s (a ^^ f) := by
  dsimp only
  rw [timing z xs _ (mode p q false) (mode p q f)]
  have e := (route z xs (mode p q f::s::ys) b (start z _ _)).1.step
  rw [←Switch.Register.add] at e
  exact e.ready.act

theorem exchange (z : List Bool) (xs : List Record) (p q : Bool)
    (s : Record) (ys : List Record) (b : Bool) :
    let x := seed z (xs++mode p q false::s::ys) b
    let y := seed z (xs++mode p q true::s::ys) b
    let t := elapsed z xs (mode p q false::s::ys)+ticks z (s::ys)
    let u := t+ticks z ys
    let i := (↑(size z (s::ys)):Int)
    let j := (↑(size z ys):Int)
    (∀k,(x k ^^ y k)=decide (k=i)) ∧
    same (right x t) (right y t) (size z (s::ys)) ∧
    (right x t i ^^ right y t i)=true ∧
    (right x u (j+2) ^^ right y u (j+2))=true ∧
    (right x u (j+5) ^^ right y u (j+5))=true := by
  dsimp only
  have a := nextAction z xs p q false s ys b
  have c := nextAction z xs p q true s ys b
  have f := (handoff z xs (mode p q false) s ys b).2.2.2.2
  have g := (handoff z xs (mode p q true) s ys b).2.2.2.2
  rw [timing z xs _ (mode p q true) (mode p q false)] at g
  refine ⟨single z xs p q _ b,?_,?_,?_,?_⟩
  · intro j l
    rw [f j l,g j l]
    have w := single z xs p q (s::ys) b j
    rw [decide_eq_false (by omega)] at w
    exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ w
  · have h := a.sender.1
    have k := c.sender.1
    rw [show port (↑(size z ys)) (stage z ys)=↑(size z (s::ys)) by
      rw [grow,Int.natCast_add,Int.natCast_mul];rfl] at h k
    rw [h,k]
    simp
  · rw [show ticks z ys=delay (stage z ys) by rfl,a.memory.1,c.memory.1,left,left]
    simp
  rw [show ticks z ys=delay (stage z ys) by rfl,a.memory.2.2.2.1,c.memory.2.2.2.1,other,other]
  simp

end Rule30.WriteChain.Select
