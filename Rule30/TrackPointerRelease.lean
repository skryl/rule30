import Rule30.TrackPointerCycle

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {u : Word} (h : u≠[]) {t j : Nat} {b : Bool} {v : Word}

include h in
/-- It is safe to start the slow pulse at the decision, avoiding any
retraction on a low head. The extra 2F ticks leave a further 6F ticks
until the next first hit. -/
theorem resume (e : epoch u+t=launch j (b::v)) (w : Word) :
    let p := reading u
    let a := t+2^j
    let c := t+3*2^j
    let r := if b then w else []
    ∃n z,Wait p a c r n (decide (v++r=[])) ∧
      epoch u+z=launch (j+3) (v++r) ∧ n=z+(if b then 2*2^j else 0) := by
  dsimp only
  have y := (measured e).2.2
  by_cases l : (if b then w else [])=[]
  · rw [l,List.append_nil]
    refine ⟨t+3*2^j,_,?_,y,?_⟩
    · rw [Wait,if_pos rfl]
      exact ⟨rfl,(decide_eq_true_iff).trans (empty h _ _ y).symm⟩
    rw [choice,(measured e).1]
    split <;> omega
  have f : b=true := by cases b <;> simp_all
  subst b
  simp only [if_true] at l ⊢
  let d := 2^(limit (j+3) v)*body w
  have x := room j v w l
  have p : v++w≠[] := by simp [l]
  refine ⟨t+3*2^j+d,t+2^j+d,?_,?_,by omega⟩
  · rw [Wait,if_neg l]
    exact ⟨by unfold d;omega,arm h e _ l,decide_eq_false p⟩
  unfold d
  rw [Queue.added,Nat.add_comm (2^(limit (j+3) v)*body w),
    ←Nat.add_assoc,←Nat.add_assoc,e,short]

end Rule30.TrackPointer
