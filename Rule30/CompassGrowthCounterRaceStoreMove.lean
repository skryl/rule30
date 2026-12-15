import Rule30.CompassGrowthCounterRaceStoreStep

/-!
The X comparison and local Y probes use the same port law
as the two-probe installation. During refill there is no local
probe. The transition reads the delayed INC X writes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
open Stop (detector)

variable {p x y i s m : Nat} {r : Option (Fin 13)} {z : Row}

theorem fromX (y : Nat) (a : i≤p) (b : i≤x) :
    Two.step (program p) (test p i (x-i) y)=
      branchX p i (x-i) y (run (board p x (plan y)) (meet i)) := by
  rw [chooseX a b,branchX,branchX,(compareRead _ a b).1,(compareRead _ a b).2.1,
    (compareRead _ a b).1,(compareRead _ a b).2.1]

theorem firstStep (y : Nat) (a : i≤p) (b : i≤x) :
    Move (Two.step (program p) (test p i (x-i) y)) (run (board p x (plan y)) (beginAt i)) := by
  have h := lagY i
  rw [fromX y a b,branchX,(compareRead _ a b).1,(compareRead _ a b).2.1]
  by_cases u : i=x ∧ i=p
  · obtain ⟨rfl,rfl⟩ := u
    rw [decide_eq_true rfl,if_pos rfl,if_pos rfl]
    apply between (v:=visit i 2) (by unfold meet at h;unfold visit;omega)
      (.down (start i y) 0 (by omega))
    intro t l f
    by_cases g : t≤meet i
    · exact Cascade.safe _ a b g
    exact (start i y).safe (by omega) (by unfold visit at f;unfold finish visit;omega)
  apply between (v:=meet i+1) (by omega) _ (fun t _ _ => Cascade.safe _ a b (by omega))
  by_cases e : i=x
  · subst x
    rw [decide_eq_true rfl,if_pos rfl,decide_eq_false (by omega),if_neg (by decide)]
    refine .stop _ _ ⟨22,?_⟩
    rw [←run_add,show meet i+1+22=meet i+23 by omega]
    exact (Stop.fires _).mpr (low _ (by omega)).1
  rw [decide_eq_false e,if_neg (by decide)]
  by_cases g : i=p
  · subst i
    rw [decide_eq_true rfl,if_pos rfl]
    refine .stop _ _ ⟨33,?_⟩
    rw [←run_add,show meet p+1+33=meet p+34 by omega]
    exact (Stop.fires _).mpr (high _ (by omega)).1
  rw [decide_eq_false g,if_neg (by decide),Nat.sub_sub]
  exact .first x y (i+1) (by omega) (by omega)

theorem downStep (a : Pass p s m y r z) (b : i≤y) :
    Move (Two.step (program p) (drain p y i)) (run z (visit p (m+i))) := by
  have f := downRead a b
  have t := a.stage.roomFor (i:=m+i) (by omega)
  rw [fromY a b,fromDrain,f.1]
  by_cases h : i=y
  · subst i
    rw [decide_eq_true rfl,if_pos rfl]
    by_cases q : y=0
    · subst y
      rw [if_pos rfl]
      apply a.move (v:=finish p (m+0)+1) (by omega) (by unfold finish;omega) (by omega)
      rw [run_add];exact .more a.last
    rw [if_neg q,f.2 rfl]
    cases e : hit (phase y)
    · rw [if_neg (by decide)]
      apply between (v:=date p m y 0) (by unfold date visit refill;omega)
        (.reload a (by omega) e 0 (by omega))
      intro k l u
      by_cases g : k≤finish p (m+y)
      · exact a.safe (by omega) g
      apply (a.next (by omega) e).safe (by omega)
      unfold date visit at u
      unfold finish visit restart lastX;omega
    rw [if_pos rfl]
    exact a.move (v:=finish p (m+y)+1) (by omega) (by unfold finish;omega) (by omega)
      (.stop _ _ (a.hot e))
  rw [decide_eq_false h,if_neg (by decide)]
  by_cases q : (i+1)%13=0
  · rw [if_pos q]
    exact a.move (v:=visit p (m+i)+1) (by omega) (by omega) (by unfold finish visit;omega)
      (.upX a i (by omega) q)
  rw [if_neg q]
  exact a.move (v:=visit p (m+(i+1))) (by omega) (by unfold visit;omega)
    (by unfold finish visit;omega) (.down a (i+1) (by omega))

theorem extraStep (a : Pass p s m y r z) (b : i<y) (h : (i+1)%13=0) :
    Move (Two.step (program p) (extra p y i)) (run z (visit p (m+i)+1)) := by
  have t := a.stage.roomFor (i:=m+i) (by omega)
  rw [extra_step _ _ _ h]
  exact a.move (v:=visit p (m+(i+1))) (by omega) (by unfold visit;omega)
    (by unfold finish visit;omega) (.down a (i+1) (by omega))

theorem backStep (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i≤y/13) :
    Move (Two.step (program p) (back p (y/13) i)) (run z (date p m y i)) := by
  have g := a.next h q
  have l : finish p (m+y)≤date p m y i := by unfold finish date visit refill;omega
  rw [direct a h q b (Int.le_refl _),route,readDebit a h q b (Int.le_refl _)]
  by_cases u : i<y/13
  · rw [decide_eq_true u,if_pos rfl]
    exact g.move (v:=date p m y i+1) l (by omega) (by unfold finish date visit restart lastX;omega)
      (.upY a h q i u)
  rw [decide_eq_false u,if_neg (by decide)]
  exact g.move (v:=visit p (restart m y+0)) l (by unfold date visit restart lastX;omega)
    (by unfold finish visit;omega) (.down g 0 (by omega))

theorem giveStep (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    (b : i<y/13) :
    Move (Two.step (program p) (give p (y/13) i)) (run z (date p m y i+1)) := by
  rw [give_step]
  exact (a.next h q).move (v:=date p m y (i+1)) (by unfold finish date visit refill;omega)
    (by unfold date visit;omega) (by unfold finish date visit restart lastX;omega)
    (.reload a h q (i+1) (by omega))

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
