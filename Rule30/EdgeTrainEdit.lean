import Rule30.EdgeTrainArrival

/-! Replacing any of the three assignments changes exactly one
cell at that tick. Of the three one-cell arrivals precisely the
corresponding bit changes. -/
namespace Rule30.EdgeTrain
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
variable {x y : Row} {a i : Int} {z v n t k : Nat} {b : Bool}

def change (w : Triple) (k : Nat) : Triple :=
  if k=0 then ⟨!w.first,w.second,w.third⟩
  else if k=1 then ⟨w.first,!w.second,w.third⟩
  else ⟨w.first,w.second,!w.third⟩

theorem turns (w : Triple) (h : k<3) (l : t<3) :
    (change w k).get t≠w.get t ↔ t=k := by
  obtain ⟨a,b,c⟩ := w
  rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl <;>
    rcases (by omega : t=0 ∨ t=1 ∨ t=2) with rfl|rfl|rfl <;> simp [change,Triple.get]

theorem edited (n : Nat) (w : Triple) (tail : Row) (h : k<3) :
    (∀t,t<k → assign n (change w k) tail t=assign n w tail t) ∧
    (∀i,assign n (change w k) tail k i≠assign n w tail k i ↔ i=emitter n k) ∧
    (∀t,t<3 → (assign n (change w k) tail (arrival n t) (site t)≠
        assign n w tail (arrival n t) (site t) ↔ t=k)) := by
  refine ⟨?_,?_,?_⟩
  · intro t l
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl
    · omega
    · rw [show t=0 by omega];rfl
    rcases (by omega : t=0 ∨ t=1) with rfl|rfl <;> rfl
  · intro i
    rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl <;>
      simp only [assign,run,row0,row1,row2,put,change] <;>
      split <;> simp_all
  intro t d
  rw [((controlled n _ tail).2.1 t d).1,((controlled n _ tail).2.1 t d).1,turns w h d]

end Rule30.EdgeTrain
