import Rule30.CompassGrowthCounterRaceMarchAdvance

/-!
Starting from a stationary pair of observers at the origin,
the local reader sees all paired tests on a single run. Its
walk to the moving Y front records the complete difference
without putting that number into the finite control.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

structure Visit (x y t : Nat) (c : State) (f : Place) : Prop where
  source : ∃ k,iterateSource single (start x y) k=c
  station : watch boot (physical x y) t=mark c.pc f
  current : At c f (run (physical x y) t)

variable {x y t k i : Nat} {c c' : State} {f f' : Place}

private theorem last_step (c : State) (k : Nat) :
    iterateSource single c (k+1)=single (iterateSource single c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (single c)

theorem Visit.step (v : Visit x y t c f) (l : c.pc≠.stop) (e : single c=c')
    (g : Follows c.pc f (run (physical x y) t) c'.pc f' k) :
    Visit x y (t+k) c' f' := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,b⟩ := v.source
    exact ⟨u+1,by rw [last_step,b,e]⟩
  · rw [plus,v.station,g.actual]
  obtain ⟨u,b,a,h,_⟩ := v.current.advance (fun w => l ((live _).mp w))
  rw [e] at a h
  obtain ⟨cmd,act,d,s⟩ := a
  obtain ⟨other,ao,j,b⟩ := g
  rw [d] at j
  cases j
  rw [run_add,←b,s]
  exact h

theorem visits (a : i≤x) (b : i≤y) :
    Visit x y (testY i) (down x y i) dock := by
  induction i with
  | zero => exact ⟨⟨0,rfl⟩,start_time _,begins _ _⟩
  | succ i ih =>
    have l : i<x := by omega
    have h : i<y := by omega
    have g := (ih (by omega) (by omega)).step (fun e => by cases e) (paidY x h)
      (moreY (by omega) h)
    rw [show testY i+27=testX i by unfold testY testX;omega] at g
    have w := g.step (fun e => by cases e) (paidX y l) (moreX l h)
    rwa [show testX i+831=testY (i+1) by unfold testY testX;omega] at w

theorem halting (h : y≤x) : Visit x y (testY y+1) (halt (x-y)) dock :=
  (visits h (Nat.le_refl _)).step (fun e => by cases e) (stopY x y) (endY h)

theorem first (h : x<y) :
    Visit x y (scan x 1) (collect (y-x) 1) (outward (offset 1)) := by
  have a := (visits (Nat.le_refl _) (Nat.le_of_lt h)).step (fun e => by cases e)
    (paidY x h) (moreY (Nat.le_refl _) h)
  rw [show testY x+27=testX x by unfold testY testX;omega] at a
  have b := a.step (fun e => by cases e) (endX x y) (begin h)
  have w := b.step (fun e => by cases e) (firstPut _) (leading h)
  rwa [show testX x+1+262=scan x 1 by unfold testX scan;omega] at w

theorem collecting (h : x<y) (l : 0<i) (a : i≤y-x) :
    Visit x y (scan x i) (collect (y-x) i) (outward (offset i)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i;exact first h
    have u := (ih (by omega) (by omega)).step (fun g => by cases g)
      (debit_step (by omega : i<y-x)) (scanRead (by omega) (by omega))
    have v := u.step (fun g => by cases g) (put_step _ _) (scanPay (by omega) (by omega))
    rwa [show scan x i+1+285=scan x (i+1) by unfold scan;omega] at v

theorem crossing (h : x<y) :
    Visit x y (testX x+286*(y-x)) (westAt true (y-x) 0) (west true (y-x) 0) := by
  have v := (collecting h (by omega) (Nat.le_refl _)).step (fun g => by cases g)
    (beginWest _) (scanEnd h)
  rwa [show scan x (y-x)+23=testX x+286*(y-x) by unfold scan testX;omega] at v

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
