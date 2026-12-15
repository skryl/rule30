import Rule30.CompassGrowthCounterRaceSumStage

/-!
After the last contact the marker stays in its invariant
forever. At all other refills the next contact is still on
the way. In either case every raw ordinary sample throughout
the X debit and adjustment interval is positive.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Stop (detector)
open Center.Reverse (word short)

variable {p s m y i t : Nat} {r : Option (Fin 13)} {z : Row}

theorem Pass.final (a : Pass p s m y r z) (h : y/13=0) (q : hit (phase y)=false) :
    Held (run z (finish p (m+y))) 6 := by
  have b := a.stage.ready
  have f := a.stage.roomFor a.stage.bound
  rw [rest,if_pos h] at b
  have w := (b.tail (by omega) True.intro ((flag a.stage.room.1 _).trans q)).empty
  rw [show finish p (m+y)%11=6 by unfold finish visit base;omega,←run_add,gap_end (by omega)] at w
  exact w

theorem Pass.stable (a : Pass p s m y r z) (h : y/13=0) (q : hit (phase y)=false)
    (l : finish p (m+y)≤t) : Held (run z t) (t%11) := by
  have g := heldAfter (a.final h q) (by decide) (t-finish p (m+y))
  have f : finish p (m+y)%11=6 := by unfold finish visit base;omega
  rw [←run_add,Nat.add_sub_of_le l,show (6+(t-finish p (m+y)))%11=t%11 by omega] at g
  exact g

theorem Pass.safe (a : Pass p s m y r z) (l : s≤t) (u : t≤finish p (m+y)) :
    ¬detector.fires (run z t) := by
  have g := a.stage.safe (k:=t-s) (by unfold gap;omega)
  rw [←run_add,Nat.add_sub_of_le l] at g
  exact g

theorem Pass.dark (a : Pass p s m y r z) (q : hit (phase y)=false)
    (l : s≤t) (u : t≤visit p (origin m y)) :
    ¬detector.fires (run z t) := by
  by_cases b : t≤finish p (m+y)
  · exact a.safe l b
  by_cases h : y/13=0
  · rw [Stop.fires]
    exact (a.stable h q (by omega)).1.quiet (by decide) (by unfold color;omega)
  exact (a.next (by omega) q).safe (by omega) (by unfold finish visit;unfold visit at u;omega)

theorem Pass.later (a : Pass p s m y r z) (q : hit (phase y)=false)
    (l : m+y<i) (u : i<origin m y) :
    run z (visit p i+1) 6=true := by
  by_cases h : y/13=0
  · have f := a.stable h q (t:=visit p i+1) (by unfold finish visit;omega)
    rw [show (visit p i+1)%11=7 by unfold visit base;omega] at f
    have g := (by decide +kernel : ∀ v : Fin 512,(limit 7).testBit v.val=true →
      v.val.testBit 0=true) ⟨word (run z (visit p i+1)) 6 9,short ..⟩ f.2
    simpa only [Center.word_bit _ _ (by decide : 0<9),Int.natCast_zero,Int.add_zero] using g
  rw [(a.next (by omega) q).stage.zero (by unfold finish visit;omega)
    (by omega),decide_eq_true (by omega)]

theorem Pass.unseen (a : Pass p s m y r z) (q : hit (phase y)=false)
    (b : i≤y/13) : zero (run z (date p m y i))=false := by
  unfold zero date
  have f := a.later q (i:=refill m y+13*i) (by unfold refill;omega)
    (by unfold origin lastX delay;split <;> omega)
  rw [run] at f
  rw [f];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
