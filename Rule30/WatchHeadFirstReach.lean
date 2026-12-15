import Rule30.WatchHeadFirstEdit

/-!
Check the launch ages independently of the alarm. The second generated
one at the first mark of tape 10 is too far away for its data cell to cause the alarm
at tick 18260. The earlier write at tick 1540 can and does affect it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
open Watched.Control (First)

def shift (k : Input) (n t : Nat) :=
  (boardOf k).Move 2 (Queue.data prog).length ((boardOf k).row n) t

theorem runOne :
    shift .i 0 49 ∧ (boardOf .i).Mark 2 1 ((boardOf .i).row 49) := by
  constructor
  · exact ((boardOf .i).move (table .i) (n:=0) (j:=0) (b:=true) (w:=[]) rfl 49).mpr rfl
  exact ((boardOf .i).mark (p:=goal) (s:=source [true] 1) (n:=49) ⟨3,rfl,rfl⟩).mp made.2

set_option maxRecDepth 5000 in
theorem runTen :
    shift .iz 0 385 ∧ shift .iz 385 24 ∧ shift .iz 409 3136 ∧
    ¬(boardOf .iz).Mark 2 1 ((boardOf .iz).row 385) ∧
    ¬(boardOf .iz).Mark 2 1 ((boardOf .iz).row 409) ∧
    (boardOf .iz).Mark 2 1 ((boardOf .iz).row 3545) := by
  let c := boardOf .iz
  have h := table .iz
  refine ⟨(c.move h (n:=0) (j:=0) (b:=true) (w:=[false]) rfl 385).mpr rfl,
    (c.move h (n:=385) (j:=3) (b:=false) (w:=[true]) rfl 24).mpr rfl,
    (c.move h (n:=409) (j:=6) (b:=true) (w:=[]) rfl 3136).mpr rfl,?_,?_,?_⟩
  · exact mt (c.mark (p:=goal) (s:=source [true,false] 1) (n:=385) ⟨3,rfl,rfl⟩).mpr twice.2.2.1
  · exact mt (c.mark (p:=goal) (s:=source [true,false] 2) (n:=409) ⟨6,rfl,rfl⟩).mpr twice.2.2.2.1
  exact (c.mark (p:=goal) (s:=source [true,false] 3) (n:=3545) ⟨9,rfl,rfl⟩).mp twice.2.2.2.2


set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem lastRay : (boardOf .iz).tap 10=37 := by
  have top1 : Fast.Top (boardOf .iz).x 1 (pack (load (tape .iz))) :=
    fun i => Watched.Control.right _ _ i
  apply (boardOf .iz).locate (top1.higher 36) 10
  decide +kernel

theorem lastWrite :
    Rightmost ((boardOf .iz).row 3545) ((boardOf .iz).row 2521) 37 := by
  rw [←lastRay]
  exact (boardOf .iz).contrast (j:=9) (w:=[]) rfl rfl

theorem unchanged (b : Bool) (t : Nat) (ht : t≤4080) :
    let x := encode.row [true,false]
    Watched.alarm.fires (run (trial (run x 14180) 14217 b) t) ↔
    Watched.alarm.fires (run x (14180+t)) := by
  intro x
  have eq (i : Int) (u : i≤1) :
      run (trial (run x 14180) 14217 b) t i=run x (14180+t) i := by
    rw [run_add]
    apply light_cone
    intro j _ g
    rw [trial,if_neg (by omega)]
  rw [Watched.alarm_iff,Watched.alarm_iff,eq _ (by decide),eq _ (by decide)]

theorem tooLate (b : Bool) :
    Watched.Control.First (trial (run (encode.row [true,false]) 14180) 14217 b) 4080 := by
  have z : Watched.Control.First (encode.row [true,false]) 18260 := by
    rw [prepared]
    exact (pulse .iz).2
  exact ⟨(unchanged b _ (by decide)).mpr z.1,
    fun t g => mt (unchanged b _ (by omega)).mp (z.2 _ (by omega))⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
