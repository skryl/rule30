import Rule30.CompassGrowthCounterRaceReaderRoute

/-!
Every delay joins two actual instruction observations. In
particular a move may cross from the active probe to its
unseen suffix without a report during the waiting interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Stop (detector)

variable {p s m n k i d : Nat} {ns : List Nat} {z : Row} {c : State p}

theorem remaining {t u : Nat} (g : Queue.Flare.first z t)
    (h : u≤t) (e : t-u≤33) : Soon (run z u) := by
  refine ⟨t-u,e,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le h];exact g.1
  intro j l
  rw [←run_add]
  exact g.2 _ (by omega)

theorem inside (a : Gate p s m n ns z) (h : k+d≤gap p s n+1)
    (r : At p c (run z (k+d))) : Shift c (run z k) d := by
  refine ⟨by rw [←run_add];exact r,?_⟩
  intro j l
  rw [←run_add]
  exact a.safe (by omega)

theorem room (a : Gate p s m n ns z) (l : m≤i) (u : i≤n) :
    tickAt p s i+11≤gap p s n := by
  have f := a.roomFor l
  unfold tickAt gap finish visit at *
  omega

theorem atFirst (a : Gate p s m n ns z) (h : m≤i) (u : i≤n)
    (l : k<tickAt p s i) : ¬detector.fires (run z k) :=
  a.safe (by have := room a h u;omega)

theorem across {m' n' : Nat} {ns' : List Nat}
    (a : Gate p s m n ns z)
    (b : Gate p (finish p n) m' n' ns' (run z (gap p s n)))
    (e : k+d=gap p s n+tickAt p (finish p n) m')
    (h : At p c (run (run z (gap p s n)) (tickAt p (finish p n) m'))) :
    Shift c (run z k) d := by
  refine ⟨?_,?_⟩
  · rw [←run_add,e,run_add];exact h
  intro j u
  rw [←run_add]
  by_cases w : k+j≤gap p s n
  · exact a.safe w
  rw [show k+j=gap p s n+(k+j-gap p s n) by omega,run_add]
  exact atFirst b (Nat.le_refl _) b.bound (by omega)

theorem toStop (a : Gate p s m n ns z) (e : send (phase n)=true) (x y : Nat) :
    Shift (done p x y) (run z (tickAt p s n)) 12 := by
  apply inside a (by have := room a a.bound (Nat.le_refl _);omega)
  have f := a.roomFor a.bound
  apply At.stop
  exact remaining (a.ready.hot (by omega) e) (by unfold tickAt;omega) (by unfold tickAt;omega)

theorem schedule (a : Gate p s m n ns z) (h : m≤i) (t : Nat) :
    tickAt p s (i+t)=tickAt p s i+11*t := by
  have f := a.roomFor h
  unfold tickAt visit at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
