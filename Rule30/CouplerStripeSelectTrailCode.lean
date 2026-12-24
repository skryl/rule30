import Rule30.CouplerStripeSelectTrailRecall
import Rule30.CouplerStripeSelectCodeHistory

/-! The same second channel works in the compact encoding and in the schedule that preserves the entire history. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

theorem tandem (xs : List Code.Entry) (a c : Code.Entry) (ys : List Code.Entry) (b : Bool) :
    let x := Code.seed (xs++a::c::ys) b
    let t := Code.elapsed xs
    let u := t+delay a.1
    let v := u+delay c.1
    let i := Code.size (c::ys)
    let j := Code.size ys
    let d := Code.value xs b
    let e := emit a.2 d
    Action x t i a.1 a.2 d ∧
    Match (right x v) j (output c.2 e) 7 ∧
    Tail (right x v) j e (left a.2 d) ∧
    Mix (right x (v+1)) j e (left a.2 d) (other c.2 e) := by
  dsimp only
  have h := Code.run xs (a::c::ys) b (Code.start _ _)
  have d := h.step
  rw [←Switch.Register.add] at d
  have m := h.ready.act.memory
  rw [Code.grow c ys] at m
  obtain ⟨_,g,k⟩ := useBoth d.ready m
  refine ⟨h.ready.act,?_,g,k⟩
  rw [Switch.Register.add]
  exact d.ready.write

theorem sameAddress (xs : List Code.Entry) (n : Nat) (p f : Bool) (c : Code.Entry)
    (ys : List Code.Entry) (b : Bool) :
    let x := Code.seed (xs++(n,mode p p f)::c::ys) b
    let u := Code.elapsed xs+delay n
    let v := u+delay c.1
    let i := Code.size (c::ys)
    let j := Code.size ys
    let a := Code.value xs b
    right x u i=(p ^^ f) ∧
    right x u (i+2)=(p ^^ a) ∧
    Match (right x v) j (output c.2 (p ^^ f)) 7 ∧
    right x (v+1) (j+6)=(c.2.q ^^ f ^^ a) := by
  dsimp only
  have e : emit (mode p p f) (Code.value xs b)=(p ^^ f) := by simp [emit,choose,mode]
  obtain ⟨h,w,_,m⟩ := tandem xs (n,mode p p f) c ys b
  dsimp only at m w h
  rw [e] at m w
  refine ⟨h.command.1.trans e,h.memory.1,w,m.sum.trans ?_⟩
  change ((c.2.q ^^ !(p ^^ f)) ^^ !(p ^^ Code.value xs b))=_
  cases c.2.q <;> cases p <;> cases f <;> cases Code.value xs b <;> rfl

end Rule30.WriteChain.Select.Trail
