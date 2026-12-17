import Rule30.GridLogicCascade

/-!
Two ticks update a one-bit register and, at the same time, compute
the enable bit for its next write. Both formulas use sites of the
actual row. No history of prior results enters either formula.
-/
namespace Rule30.Grid.Feedback
open Logic (awake twoLink span span_eq)
open DelayWord (replace)

def left (x : Row) := (x 4 || x 5) && (x 3 ^^ !x 2)
def right (x : Row) := (x 3 || x 4) && (x 2 ^^ !left x)

def update (x : Row) (c b a : Bool) := a ^^ (awake x && (c ^^ !b))
def enable (x : Row) (c b : Bool) := (c ^^ left x) || (b ^^ right x)

theorem span_form (a b c d e : Bool) :
    span a b c d e=(a ^^ ((d || e) && (c ^^ !b))) := by
  decide +revert

theorem register (x : Row) : run x 2 1=update x (x 1) (x 0) (x (-1)) := by
  rw [span_eq,span_form]
  rfl

theorem lateral (x : Row) :
    run x 2 2=(x 0 ^^ ((x 3 || x 4) && (x 2 ^^ !x 1))) := by
  rw [span_eq,span_form]
  rfl

theorem carried (x : Row) : run x 2 3=(x 1 ^^ left x) := by
  rw [span_eq,span_form]
  rfl

theorem control (x : Row) : awake (run x 2)=enable x (x 1) (x 0) := by
  rw [awake,carried,lateral,enable,right]
  exact (show ∀ b c d e u : Bool, ((b ^^ (e && (d ^^ !c))) || (c ^^ u))=
    ((c ^^ u) || (b ^^ (e && (d ^^ !u)))) by decide) _ _ _ _ _

theorem action (x : Row) :
    let y := run x 2
    y 1=update x (x 1) (x 0) (x (-1)) ∧
    y 3=(x 1 ^^ left x) ∧
    awake y=enable x (x 1) (x 0) ∧
    (twoLink y ↔ enable x (x 1) (x 0)=true) ∧
    run x 3 2=(y 1 ^^ enable x (x 1) (x 0)) ∧
    run x 4 1=(y (-1) ^^ (enable x (x 1) (x 0) && (y 1 ^^ !y 0))) := by
  refine ⟨register x,carried x,control x,?_,?_,?_⟩
  · rw [Logic.exact_test,control]
  · rw [←control]
    rfl
  rw [←control]
  exact register (run x 2)

/-- The current bit and the next two inputs may be replaced
simultaneously, leaving both polarity controls intact. -/
def trial (x : Row) (c b a : Bool) :=
  replace (replace (replace x 1 c) 0 b) (-1) a

theorem diagnostic (x : Row) (c b a : Bool) :
    let t := trial x c b a
    let y := run t 2
    (∀ i,i< -1 ∨ 1<i → t i=x i) ∧
    y 1=update x c b a ∧
    y 3=(c ^^ left x) ∧
    awake y=enable x c b ∧
    (twoLink y ↔ enable x c b=true) ∧
    run t 3 2=(y 1 ^^ enable x c b) := by
  dsimp only
  obtain ⟨r,p,q,g,s,_⟩ := action (trial x c b a)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i l
    simp (disch := omega) only [trial,replace,if_neg]
  · rw [r]
    simp [trial,replace,update,awake]
  · rw [p]
    simp [trial,replace,left]
  · rw [q]
    simp [trial,replace,enable,right,left]
  · rw [g]
    simp [trial,replace,enable,right,left]
  rw [s]
  simp [trial,replace,enable,right,left]

end Rule30.Grid.Feedback
