import Rule30.WatchHeadCanalSproutContrast

/-! A common stationary alarm for six installations of one
program. The marked fourth command always uses newly written
data. The two growing misses have unboundedly many raw moves. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Compass.Pulse (Word)

variable (n : Nat) (a b c : Bool)

theorem reports (h : Valid b c) (k : Nat) :
    (sender n a b c).RawReport [0,1,8,0] 3 k 0 ↔ b=true ∧ k=3 :=
  ((sender n a b c).rawMarkedStep (p:=goal) (loaded n a b c)
    ((sender n a b c).start (p:=prog) (w:=[a,b,c]) rfl) k).symm.trans (event a b c h k)

theorem works (h : Valid b c) :
    let x := (encode n).row [a,b,c]
    let q := sender n a b c
    x=q.x ∧ q.Loaded prog ∧
    (Watched.alarm.eventually x ↔ marked a b c) ∧
    (Watched.alarm.eventually x ↔ ∃ i, q.RawReport (Fast.shape prog) 3 i 0) ∧
    (b=true → Watched.Control.First x (stamp n a)) ∧
    (b=false → ∀ t, ¬Watched.alarm.fires (run x t)) := by
  have e := (result n a b c h).symm
  refine ⟨installed n a b c,loaded n a b c,e,e.trans (observed n a b c),?_,?_⟩
  · rintro rfl
    rw [installed,show c=false from h.resolve_left (by decide)]
    exact report n a
  rintro rfl t g
  rw [installed] at g
  exact silent n a c ⟨_,g⟩

theorem moves :
    let x := sender n a true false
    Wire.Command prog x 0 0 (first a) a [true,false] ∧
    Wire.Command prog x 1 (first a) 3080 true [false] ∧
    Wire.Command prog x 2 (born a) 192 false [true] ∧
    Wire.Command prog x 3 (hit a) (duration a true false 3) true [] := by
  have h := loaded n a true false
  refine ⟨Wire.legal h ?_ ?_,Wire.legal h ?_ ?_,Wire.legal h ?_ ?_,Wire.legal h ?_ ?_⟩
  all_goals try rw [age]
  all_goals cases a <;> decide +kernel

theorem positive :
    let x := sender n a true false
    let t := trigger a
    Age.Run prog x 0 3 (hit a) ∧ x.State (current a true false 3) (hit a) ∧
    x.RawReport (Fast.shape prog) 3 3 0 ∧ x.Mark 4 3 (x.row (hit a)) ∧
    run x.x (writer a) (x.tap 4+↑(writer a))=true ∧
    run x.x (fresh a) (x.tap 7+↑(fresh a))=false ∧
    run x.x (fresh a) (x.tap 10+↑(fresh a))=true ∧
    run x.x t (x.tap 10+↑t)=true ∧
    Watched.Control.First x.x (stamp n a) ∧
    Tested n a 4 (writer a) ∧ Tested n a 7 (fresh a) ∧
    Tested n a 10 (fresh a) ∧ Stopped n a 10 t := by
  intro x t
  have h := loaded n a true false
  have u : Age.Run prog x 0 3 (hit a) := by
    obtain ⟨g,j,k,_⟩ := moves n a
    refine .step (.inr ⟨h,g.2.1⟩) ?_
    rw [Nat.zero_add]
    exact .step (.inr ⟨h,j.2.1⟩) (.step (.inr ⟨h,k.2.1⟩) (.ready _))
  have q := reads n a true false
  have w := generated n a
  exact ⟨u,u.endState (x.start (p:=prog) (w:=[a,true,false]) rfl),
    (reports n a true false (.inr rfl) 3).mpr ⟨rfl,rfl⟩,(arrival a n).2.1,
    q.2.1,q.2.2,w.2.1,w.2.2,report n a,write n a,skip n a,birth n a,veto n a⟩

theorem unbounded (m : Nat) :
    let k := stage m
    let x := sender n a false true
    Age.Run prog x 0 k (count a false true k) ∧
    (current a false true k).tape.length>m ∧
    x.parse (x.row (count a false true k)) (3*k) (current a false true k).tape=true ∧
    (∀ t, ¬Watched.alarm.fires (run x.x t)) := by
  intro k x
  refine ⟨runTo a n k,?_,(launchAt a false true n k (grows a k).1).2.1,?_⟩
  · rw [expands];omega
  intro t h
  exact silent n a true ⟨_,h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
