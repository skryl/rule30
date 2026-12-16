import Rule30.PentaTollEyeLatchRegisters

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Two.Feedback
open Five (Held State packet)
open Station (Mode Card)
set_option Elab.async false
variable {x y z : Row} {q b r u : Bool}

/-- The indicated predecessor is sensitive to a single flip in that row. -/
def exposed (w : Row) (i j : Int) : Prop :=
  i=j-1 ∨ (i=j ∧ w (j+1)=false) ∨ (i=j+1 ∧ w j=false)

def flip (w : Row) (i : Int) : Row := fun s => if s=i then !w s else w s

theorem active {i j : Int} (h : exposed x i j) :
    step (flip x i) j ≠ step x j := by
  have a : j+1≠j-1 := by omega
  have c : j≠j-1 := by omega
  have d : j≠j+1 := by omega
  rcases h with rfl | ⟨rfl,b⟩ | ⟨rfl,b⟩
  · simp [step,flip,a,c,localRule]
  · simp [step,flip,c.symm,d.symm,b,localRule]
  · simp [step,flip,a.symm,d,b,localRule]

/-- When the two outputs disagree, follow a disagreeing predecessor
with a sensitive edge on at least one of the two histories. -/
theorem predecessor {j : Int} (e : step x j ≠ step y j) :
    ∃i, x i≠y i ∧ (exposed x i j ∨ exposed y i j) := by
  by_cases a : x (j-1)=y (j-1)
  · have l : (x j || x (j+1)) ≠ (y j || y (j+1)) := by
      intro h
      exact e (by rw [step,step,localRule,localRule,a,h])

    by_cases b : x j=y j
    · have p : x (j+1)≠y (j+1) := by intro g; exact l (by rw [b,g])
      have w : x j=false := by
        cases f : x j
        · rfl
        · rw [←b,f] at l; exact False.elim (l rfl)
      exact ⟨_,p,Or.inl (Or.inr (Or.inr ⟨rfl,w⟩))⟩
    refine ⟨_,b,?_⟩
    cases z : x (j+1) with
    | false => exact Or.inl (Or.inr (Or.inl ⟨rfl,z⟩))
    | true =>
      cases k : y (j+1) with
      | false => exact Or.inr (Or.inr (Or.inl ⟨rfl,k⟩))
      | true => exact False.elim (l (by simp [z,k]))
  exact ⟨_,a,Or.inl (Or.inl rfl)⟩

end Rule30.Penta.Toll.EyeLatch
