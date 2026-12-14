import Rule30.CompassGrayFeedback

/-!
Changing the selected output changes a future physical decision
to stop or pass. The required blank gap survives for either
replacement. Only one cell needs to differ at the edit tick.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray.Panel
open Ruler (frame add)
open HeadContact (Reaches Stops reaches_iff stops_iff)

variable (q : Panel)

theorem branch {n j : Nat} (s : j=index n) (x : Row)
    (same : ∀ i>q.receiver j, x i=q.written n j i) :
    let r := q.receiver j
    let y := frame x (q.remaining n j)
    let v := x r ^^ q.bias j
    let d := q.distance (j+1)
    Reaches y q.source d ∧ (Stops y q.source d ↔ v=true) ∧
      (Reaches y q.source (d+1) ↔ v=false) := by
  let y := frame x (q.remaining n j)
  let r := q.receiver j
  let d := q.distance (j+1)
  have a := q.change (Nat.le_of_eq s) x same
  obtain ⟨m,e⟩ := (reached ..).mpr (promoted s).1
  have f := (q.carry (Nat.le_refl _) e).1
  obtain ⟨p,u,h⟩ := q.geometry (j+1)
  rw [h] at f
  have t : q.source-↑d=r := u
  have src : y q.source=true := (a.2 _ f.order).trans f.first
  have g (i : Int) (lo : r<i) (hi : i<q.source) : y i=false :=
    (a.2 _ lo).trans (f.gap _ lo hi)
  have base : Reaches y q.source d :=
    (reaches_iff src).mpr (fun i lo hi => g i (by omega) hi)
  have raw : y r=(x r ^^ q.bias j) := a.1
  refine ⟨base,?_,?_⟩
  · rw [stops_iff src p,←reaches_iff src,and_iff_right base,t,raw]
  rw [reaches_iff src,←raw]
  constructor
  · intro c
    exact c r (by change q.source-↑(d+1:Nat)<r;omega) f.order
  intro low i lo hi
  by_cases l : i=r
  · rw [l];exact low
  change q.source-↑(d+1:Nat)<i at lo
  exact g i (by omega) hi

def flip (n j : Nat) : Row := fun i =>
  if i=q.receiver j then !q.written n j i else q.written n j i

theorem opposite {n j : Nat} (s : j=index n) :
    let y := frame (q.flip n j) (q.remaining n j)
    let z := q.rowAt (n+2^j)
    let r := q.receiver j
    let d := q.distance (j+1)
    (∀ i>r, y i=z i) ∧ y r=(!z r) ∧
      (Stops z q.source d ↔ Reaches y q.source (d+1)) ∧
      (Stops y q.source d ↔ Reaches z q.source (d+1)) ∧
      (frame y 1 (r-1) ^^ y (r-1))=(!(frame z 1 (r-1) ^^ z (r-1))) := by
  have eq (i : Int) (hi : q.receiver j<i) : q.flip n j i=q.written n j i :=
    if_neg (by omega)
  have same (i : Int) (_ : q.receiver j<i) : q.written n j i=q.written n j i := rfl
  have a := q.change (Nat.le_of_eq s) _ eq
  have b := q.branch s _ eq
  have c := q.branch s _ same
  have u := q.diagnostic s _ eq
  have v := q.diagnostic s _ same
  have r := q.resumes (Nat.le_of_eq s)
  rw [r] at c v
  have f : q.flip n j (q.receiver j)=(!q.written n j (q.receiver j)) := by simp [flip]
  dsimp only
  refine ⟨a.2,?_,?_,?_,?_⟩
  · rw [a.1,v.1,f];simp
  · rw [c.2.1,b.2.2,f];simp
  · rw [b.2.1,c.2.2,f];simp
  rw [u.2.2,v.2.2,f]
  exact (show ∀ a b e h : Bool, ((a ^^ (!e ^^ h)) ^^ a)=(!((b ^^ (e ^^ h)) ^^ b))
    by decide) _ _ _ _

theorem unbounded (n j limit : Nat) (x y : Bool) :
    ∃ m t, limit<t ∧ frame (q.rowAt n) t=q.rowAt m ∧
      j=index m ∧ (state m).record j=x ∧ (state m).record (j+1)=y ∧
      (state (m+2^j+1)).record (j+1)=(y ^^ !x) := by
  obtain ⟨m,b,s,u,v,_⟩ := independent j x y (state (n+limit+1))
  rw [rankAt] at b
  let t := m-n
  have f := q.progress n t
  refine ⟨m,q.laps n t,by unfold t at *;omega,?_,s,u,v,?_⟩
  · rw [rowAt,q.again,show n+t=m by unfold t;omega];rfl
  rw [target s,Gray.change,v,u,decide_eq_true s]
  simp

end Rule30.Rotor.Front.Pair.Compass.Gray.Panel
