import Rule30.CompassGrowthCounterRaceStoreErase

/-!
Relate each actual decision row to the ordinary two-register
table. The initial comparison starts at time zero. Every Y and
refill decision samples its own present row. The register is
never reset between two Y passes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
open Stop (detector)
open Beacon (Task)

inductive Rel (p : Nat) : State p → Row → Prop where
  | first (x y i : Nat) (a : i≤p) (b : i≤x) :
      Rel p (test p i (x-i) y) (run (board p x (plan y)) (beginAt i))
  | down {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i≤y) :
      Rel p (drain p y i) (run z (visit p (m+i)))
  | upX {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i<y) (c : (i+1)%13=0) :
      Rel p (extra p y i) (run z (visit p (m+i)+1))
  | reload {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i≤y/13) :
      Rel p (back p (y/13) i) (run z (date p m y i))
  | upY {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i<y/13) :
      Rel p (give p (y/13) i) (run z (date p m y i+1))
  | stop (x y : Nat) {z : Row} (a : detector.eventually z) : Rel p (done p x y) z
  | more {z : Row} (h : Held z 6) : Rel p (bonus p) (run z 1)
  | growth (s : Task) (z : Row) (h : Visit s z) : Rel p (late p s) z

def Move {p : Nat} (c : State p) (z : Row) :=
  ∃ d : Nat,0<d ∧ Rel p c (run z d) ∧ ∀ i<d,¬detector.fires (run z i)

variable {p s m y i x u v : Nat} {r : Option (Fin 13)} {z : Row}

theorem between {c : State p} (l : u<v) (f : Rel p c (run z v))
    (b : ∀ t,u≤t → t<v → ¬detector.fires (run z t)) : Move c (run z u) := by
  refine ⟨v-u,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (by omega)];exact f
  intro t h
  rw [←run_add];exact b _ (by omega) (by omega)

theorem Pass.safe (a : Pass p s m y r z) (l : s≤u) (b : u≤finish p (m+y)) :
    ¬detector.fires (run z u) := by
  have g := a.stage.safe (k:=u-s) (by unfold gap;omega)
  rw [←run_add,Nat.add_sub_of_le l] at g
  exact g

theorem Pass.move (a : Pass p s m y r z) {c : State p}
    (l : s≤u) (b : u<v) (g : v≤finish p (m+y)+1)
    (f : Rel p c (run z v)) : Move c (run z u) :=
  between b f (fun _ _ _ => a.safe (by omega) (by omega))

theorem Pass.last (a : Pass p s m 0 r z) : Held (run z (finish p (m+0))) 6 := by
  have f := a.stage.roomFor a.stage.bound
  have b := a.stage.ready
  rw [rest,if_pos rfl] at b
  have h := (b.tail (by omega) True.intro (cold a.stage.room.1)).empty
  rw [show finish p (m+0)%11=6 by unfold finish visit base;omega,←run_add,
    gap_end (by omega)] at h
  exact h

theorem Pass.hot (a : Pass p s m y r z) (b : hit (phase y)=true) :
    detector.eventually (run z (finish p (m+y)+1)) := by
  have f := a.stage.exit ((flag a.stage.room.1 y).trans b)
  have g := a.stage.roomFor a.stage.bound
  rw [←run_add,←Nat.add_assoc,gap_end (by omega)] at f
  exact f

theorem downRead (a : Pass p s m y r z) (b : i≤y) :
    let w := run z (visit p (m+i))
    zero w=decide (i=y) ∧ (i=y → stop w=hit (phase i)) := by
  have h := a.stage.roomFor (i:=m+i) (by omega)
  have g := a.stage.raw (i:=m+i) (by omega) (by omega)
  rw [tickAt,←run_add,Nat.add_sub_of_le (by omega)] at g
  exact ⟨g.1.trans (by simp),fun _ => ((g.2.2 (by omega)).1).trans (flag a.stage.room.1 i)⟩

theorem fromY (a : Pass p s m y r z) (b : i≤y) :
    Two.step (program p) (drain p y i)=fromDrain p y i (run z (visit p (m+i))) := by
  have f := downRead a b
  simp only [down_step _ _ _ b,fromDrain,f.1,decide_eq_true_eq]
  by_cases e : i=y
  · rw [if_pos e,if_pos e,f.2 e]
  rw [if_neg e,if_neg e]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
