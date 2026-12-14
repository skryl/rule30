import Rule30.CompassDuetHeader

/-!
The two headers are independent physical inputs. Even allowing
arbitrary shifts in moving-frame time, no row from one orbit
coincides with a row from the other. The left endpoint fixes
the absolute age from the seed. The header bit persists as a
rightmost difference at equal ages.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Ruler (frame)

theorem seeds : Rightmost (device false).e.seed (device true).e.seed 3 := by
  constructor
  · change HeadSplit.header 7 49 3≠HeadSplit.header 7 54 3
    decide
  intro j h
  change HeadSplit.header 7 49 j=HeadSplit.header 7 54 j
  by_cases e : 8<j
  · rw [HeadSplit.above _ _ _ (by omega),HeadSplit.above _ _ _ (by omega)]
  have u : j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl <;> decide

theorem edge (b : Bool) (t : Nat) :
    frame (device b).e.seed t (-2*(t:Int))=true ∧
      ∀ j< -2*(t:Int), frame (device b).e.seed t j=false := by
  have h := (device b).e.start.after t
  have v : (device b).e.site=0 := rfl
  constructor
  · rw [frame,show -2*(t:Int)+t=(device b).e.site-t by omega];exact h.1
  intro j u
  exact h.2 _ (by omega)

theorem distinct (s t : Nat) :
    frame (device false).e.seed s≠frame (device true).e.seed t := by
  intro h
  by_cases e : s=t
  · rw [e] at h
    apply (Ruler.front seeds t).1
    rw [h]
  by_cases g : s<t
  · have f := (edge false s).2 (-2*(t:Int)) (by omega)
    rw [h,(edge true t).1] at f;contradiction
  have f := (edge true t).2 (-2*(s:Int)) (by omega)
  rw [←h,(edge false s).1] at f;contradiction

theorem original (b : Bool) (n : Nat) :
    (device b).row n=frame (device b).e.seed (2048*Chime.phase n+1) := by
  rw [Chime.Panel.row,Chime.Panel.fromSeed,spacing]

theorem disjoint (n m s t : Nat) :
    frame ((device false).row n) s≠frame ((device true).row m) t := by
  rw [original,original,←Ruler.add,←Ruler.add]
  exact distinct _ _

theorem retained (n t : Nat) :
    Rightmost (frame ((device false).row n) t) (frame ((device true).row n) t) 3 := by
  rw [original,original,←Ruler.add,←Ruler.add]
  exact Ruler.front seeds _

end Rule30.Rotor.Front.Pair.Compass.Duet
