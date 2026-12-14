import Rule30.CompassChimeTrack

/-!
One edit after the measured decision. Restart the ordinary return
predicate at that command's already determined boundary. Every
intermediate accepted time is identical. The next one differs.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime.Panel
open Turn (near top)
open Ruler (frame)

variable (q : Panel)

def edited (j : Nat) :=
  let n := near j
  let t := 29*q.pulse j
  frame (Turn.flip (frame (q.row n) t) (q.tap (j+1))) (q.ticks n-t)

theorem startsEdited (j : Nat) :
    Rightmost (q.edited j) (q.row (Turn.step (near j))) (q.tap (j+1)) := by
  have u := Turn.contrast (frame (q.row (near j)) (29*q.pulse j)) (q.tap (j+1))
    (q.ticks (near j)-29*q.pulse j)
  rw [←Ruler.add,Nat.add_sub_of_le (Nat.le_of_lt (q.marked j).2.2.2.2),q.transition] at u
  exact u

theorem persists (j m : Nat) :
    let n := Turn.step (near j)
    Rightmost (frame (q.edited j) (q.elapsed n m)) (q.row (label n m)) (q.tap (j+1)) := by
  have u := Ruler.front (q.startsEdited j) (q.elapsed (Turn.step (near j)) m)
  rw [(q.reaches _ _).2.2] at u
  exact u

theorem intact {j m : Nat} (h : label (Turn.step (near j)) m≤top (j+4)) :
    let n := Turn.step (near j)
    ∀ t, q.returns (q.edited j) m t ↔ t=q.elapsed n m := by
  let n := Turn.step (near j)
  apply q.timed
  intro i hi t
  have a : n≤label n i := Nat.le_trans (Nat.le_add_right _ _) (Turn.increase _ _)
  have b : label n i<top (j+4) := Nat.lt_of_lt_of_le (higher n hi) h
  rw [q.preserve a b (q.persists j i),q.alarm]

theorem changed {j m : Nat} (h : label (Turn.step (near j)) m=top (j+4)) :
    let n := Turn.step (near j)
    let s := q.elapsed n m
    let y := frame (q.edited j) s
    let d := q.deadline y (j+1)
    (∀ i≤m, ∀ t, q.returns (q.edited j) i t ↔ q.returns (q.row n) i t) ∧
      q.Contact (frame (q.row n) s) (j+1) false ∧ q.Contact y (j+1) true ∧
      0<d ∧ s+8*d<q.elapsed n (m+1) ∧
      ∀ t, q.returns (q.edited j) (m+1) t ↔ t=s+d := by
  let n := Turn.step (near j)
  have e := q.persists j m
  dsimp only at e ⊢
  rw [h] at e
  have a := q.cutoff e
  obtain ⟨u,v,b⟩ := q.earlier e
  rw [(q.reaches _ _).2.2,h,q.plus,h]
  refine ⟨?_,a.1,a.2,u,Nat.add_lt_add_left v _,q.extend (q.intact (Nat.le_of_eq h)) b⟩
  intro i lo t
  have g : label n i≤top (j+4) := by
    by_cases z : i=m
    · rw [z];exact Nat.le_of_eq h
    exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (higher n (by omega : i<m)) h)
  rw [q.exactReturns]
  exact q.intact g t

theorem witness (j : Nat) :
    let n := Turn.step (near j)
    ∃ m d, label n m=top (j+4) ∧ 0<d ∧ q.elapsed n m+8*d<q.elapsed n (m+1) ∧
      (∀ i≤m, ∀ t, q.returns (q.edited j) i t ↔ q.returns (q.row n) i t) ∧
      ∀ t, q.returns (q.edited j) (m+1) t ↔ t=q.elapsed n m+d := by
  obtain ⟨m,h⟩ := fromNear j
  obtain ⟨a,_,_,b,c,d⟩ := q.changed (show label (Turn.step (near j)) m=top (j+4) from h)
  exact ⟨m,_,h,b,c,a,d⟩

end Rule30.Rotor.Front.Pair.Compass.Chime.Panel
