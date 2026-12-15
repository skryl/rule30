import Rule30.ForwardLoomMedianDates

/-! A generated marked head or genuine low at the same
ordinal for every choice of the two independent input fields.
The earlier high is the causal input to the receiver. -/
namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state)

theorem hard : ¬regular (fun w => Elm.alarm (run (code.row w))) :=
  nonregular (fun _ _ _ h => heard h)

theorem word : ¬regular (fun w => Elm.detector.eventually (code.row w)) :=
  nonregular (fun _ _ _ h => detected h)

variable {d : Nat} {u v : Bits} (h : Fits d u v)

theorem works :
    let w := raw d u v
    let x := code.row w
    let q := reader h
    let t := stamp w (index d)
    let b := choice u v
    x=q.x ∧ simulation.Rel (beginAt d u v) x ∧ q.Loaded program ∧
    q.tap (address d+1)=ray d ∧ t<commit d ∧
    run x t (ray d+↑t)=b ∧ run x (commit d) (receiver d)=(!b) ∧
    (Elm.alarm (run x) ↔ Reaches (beginAt d u v)) ∧
    (Elm.alarm (run x) ↔ Elm.detector.eventually x) ∧
    (Elm.alarm (run x) ↔ q.RawReport (shape program) 22 (index d) 0) ∧
    (Elm.alarm (run x) ↔ b=true) ∧
    (Elm.alarm (changed d u v) ↔ b=false) := by
  have z := before h
  have a := heard h
  have e := (report h).1.1
  exact ⟨actual h,initialized h,loaded h,location h,Nat.lt_trans z.1 z.2.1,
    (command h).2.2.2.1,receive h,a,a.trans (detected h).symm,
    e.trans (command h).2.2.2.2.1.symm,e,(invert h).1.1.trans (by rw [Bool.not_eq_true'])⟩

theorem genuine (l : u.count true=v.count true) :
    let w := raw d u v
    let q := reader h
    let t := stamp w (index d)
    state program w (index d)=finish true ∧ t=time d u v true ∧
    q.RawReport (shape program) 22 (index d) 0 ∧
    (∀ j<index d,¬q.RawReport (shape program) 22 j 0) ∧
    q.Mark 24 22 (q.row (age d u v true)) ∧
    Elm.First (run (code.row w)) (date d) ∧
    edit d u v=Alder.change (code.row w) t (ray d+↑t) ∧
    ¬q.Mark 24 22 (editedView d u v) ∧
    ¬Elm.alarm (edit d u v) ∧ ¬Elm.alarm (changed d u v) := by
  have z : choice u v=true := decide_eq_true l
  have e := real h
  rw [z] at e
  have s : stamp (raw d u v) (index d)=time d u v true := by rw [stamp,e.2];rfl
  refine ⟨e.1,s,(reports h _).mpr ((accepted h).mpr l),(command h).2.2.2.2.2,
    high h,(report h).2 z,?_,noMark h,fun f => Bool.false_ne_true ((erased h).2.2.1.1.mp f),
    fun f => (reverse h).mp f ((source h).mpr l)⟩
  rw [s];rfl

theorem rejected (l : u.count true≠v.count true) :
    let w := raw d u v
    let q := reader h
    let t := stamp w (index d)
    state program w (index d)=finish false ∧ t=time d u v false ∧
    time d u v true<t ∧ run q.x t (ray d+↑t)=false ∧
    ¬q.Mark 24 22 (q.row (age d u v false)) ∧
    q.Mark 24 22 (q.row (age d u v true)) ∧
    (∀ j,elapsed program w j≠age d u v true) ∧
    (∀ j,¬q.RawReport (shape program) 22 j 0) ∧
    (∀ k,∃ j≥k,writes (state program w j)) ∧
    Mirror.Report (run q.x) (date d) false ∧
    Mirror.Report (edit d u v) (date d) false ∧
    Elm.alarm (changed d u v) := by
  have z : choice u v=false := decide_eq_false l
  have e := real h
  rw [z] at e
  have s : stamp (raw d u v) (index d)=time d u v false := by rw [stamp,e.2];rfl
  have b := denied h l
  refine ⟨e.1,s,?_,?_,low h,high h,spurious h l,
    fun j r => (b j).1 ((reports h j).mp r),b.recurs,?_,(erased h).2.2,
    (reverse h).mpr (fun f => l ((source h).mp f))⟩
  · rw [s];exact separated h
  · rw [s,←actual h];exact sense h false
  rw [←actual h]
  exact z ▸ report h

end Rule30.ForwardLoom.Median
