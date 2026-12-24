import Rule30.CouplerStripeSelectTrailChain

/-! A constant outgoing address can hide the old decision. The next receiving pair still uses the old decision one tick after its write. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

theorem recall (z : List Bool) (xs : List Record) (p f : Bool)
    (s : Record) (ys : List Record) (b : Bool) :
    let r := mode p p f
    let x := seed z (xs++r::s::ys) b
    let t := elapsed z xs (r::s::ys)
    let u := t+ticks z (s::ys)
    let v := u+ticks z ys
    let i := (↑(size z (s::ys)):Int)
    let j := (↑(size z ys):Int)
    let a := follow xs b
    let c := p ^^ f
    right x u i=c ∧
    right x u (i+2)=(p ^^ a) ∧
    Match (right x v) j (output s c) 7 ∧
    right x (v+1) (j+6)=(s.q ^^ f ^^ a) := by
  dsimp only
  have e : emit (mode p p f) (follow xs b)=(p ^^ f) := by simp [emit,choose,mode]
  obtain ⟨h,_,_,m,_⟩ := linked z xs (mode p p f) s ys b
  rw [e] at m
  have d := (route z xs (mode p p f::s::ys) b (start z _ _)).1.step
  rw [←Switch.Register.add,e] at d
  refine ⟨h.command.1.trans e,h.memory.1,?_,m.sum.trans ?_⟩
  · rw [Switch.Register.add]
    exact d.ready.write
  change ((s.q ^^ !(p ^^ f)) ^^ !(p ^^ follow xs b))=_
  cases s.q <;> cases p <;> cases f <;> cases follow xs b <;> rfl

def straight : Nat → List Record
  | 0 => []
  | k+1 => mode true false false :: straight k

theorem through (k : Nat) (b : Bool) : follow (straight k) b=b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [straight,follow,ih]
    cases b <;> rfl

theorem length (k : Nat) : (straight k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [straight,List.length_cons,ih]

end Rule30.WriteChain.Select.Trail
