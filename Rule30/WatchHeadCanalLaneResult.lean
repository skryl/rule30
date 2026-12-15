import Rule30.WatchHeadCanalLaneCode

/-! A generated parent, its marked child and a long westward
return. The common inverse preparation depends on the period
and the number of stations. The input changes one separate cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Fast (Clock)
open Dock.Seed (prog goal source)

variable (m n : Nat)

theorem works (b : Bool) :
    let x := (code m n).row (tape b)
    let c := sender m n b
    x=c.x ∧ c.Loaded prog ∧
    (Watched.alarm.eventually x ↔ Halts CTS.next goal.marked (source (tape b))) ∧
    (Watched.alarm.eventually x ↔ ∃ k, c.RawReport (Fast.shape prog) 1 k 0) ∧
    (b=true → Watched.Control.First x (report m n)) ∧
    (b=false → ∀ t, ¬Watched.alarm.fires (run x t)) := by
  rw [installed]
  intro x c
  have h : Watched.alarm.eventually x ↔ Dock.Seed.marked (tape b) :=
    (result m n b).trans (target b).symm
  refine ⟨rfl,loaded m n b,h,h.trans (observed m n b),?_,?_⟩
  · intro p;subst b;exact (first m n).1
  intro p t k
  subst b
  exact silence m n ⟨t,k⟩

theorem launch :
    let c := live m n
    let t := T m
    let a := station m n+13
    c.tap 10+↑t=a ∧ c.row 3545 (c.tap 10)=true ∧
    c.parse (c.row 3545) 9 [true]=true ∧ c.Mark 2 1 (c.row 3545) ∧
    (∀ i<t, ¬Watched.alarm.fires (run c.x i)) ∧
    Watched.Control.First (run c.x t) (wait m n) ∧
    ¬Watched.alarm.eventually (flip (run c.x t) a) ∧
    ¬c.Mark 2 1 (damage m n 10 t 0) := by
  intro c t a
  have z : c.tap 10+↑t=a := by
    dsimp only [a,c,t]
    rw [(pins m n).2.2.2,root,Int.sub_add_cancel]
  have f : run c.x t a=true := by
    rw [←z]
    exact (data m n).2.2.2
  have g : Gate (run c.x t) (site (distance m n)) 0xa23 := landing m n true
  refine ⟨z,(data m n).2.2.2,(moves m n).2.2.2.1,(command m n).2.1,
    fun i l => noPrelude m n true i (Nat.le_of_lt l),fires (g.dispatch (distance m n)).1,
    ?_,unmarked m n (r:=10) (t:=T m) (d:=0) (Nat.add_zero _) (by decide)⟩
  rw [flip,f]
  exact absent g.cut

theorem generated :
    let c := live m n
    let p := parent m
    let d := lag m
    c.parse (c.row 409) 6 [true]=true ∧
    c.row 409 (c.tap 7)=true ∧
    run (edit m n 7 p) d (station m n+13)=false ∧
    ¬c.Mark 2 1 (damage m n 7 p d) ∧
    ¬c.Mark 2 1 (damage m n 7 (near m) 4) ∧
    ¬Watched.alarm.eventually (late m n) := by
  exact ⟨(moves m n).2.2.1.1,(data m n).2.2.1,(removeParent m n).1,(removeParent m n).2,
    unmarked m n (finalFour m) (by decide),lateSilence m n⟩

theorem scale :
    63810≤T m ∧ m<T m ∧ 41*↑(T m)<station m n ∧
    129*T m+129*n<wait m n ∧ T m+129*T m+129*n<report m n := by
  unfold station site report wait distance T P span
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
