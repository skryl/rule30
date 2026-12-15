import Rule30.CompassGrowthCounterSwitchSuffix

/-!
Changing the incoming control site during execution chooses a different
live PC on the same two registers. The resulting suffix implements that
machine's entire future halting decision, at the same receiver and time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
open Stop (detector)

variable {k : Nat} (p : Program k) (m : Money) (b : Bool) (t : Nat) (v : Bool)

def edited := Growth.replace (run (row p m b) t) (site (count k m) t) v

theorem edit (h : t≤endCycle k m) : Cut p m t v (edited p m b t v) := by
  have g := Nat.le_trans h (through (k:=k) m)
  have a := (Line.continuation (stream p m) (count k m) b g).replace v
  rw [Line.position _ _ g] at a
  exact ⟨a,by simp [Seen,edited,run,Growth.replace],h⟩

theorem rerouted (h : t≤endCycle k m) :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (candidate p m t v) ↔
      detector.eventually (edited p m b t v) :=
  (edit p m b t v h).complete

theorem restart (h : t≤endCycle k m) (g : (state p m b t).pc≠none) :
    let s := {state p m b t with pc := some (slot k t,v)}
    let y := edited p m b t v
    (∀ j,j≠site (count k m) t → y j=run (row p m b) t j) ∧
      step y (site (count k m) t-1)=transition p m t v ∧
      (Halts (Two.step (machine p)) (Two.stopped (machine p)) s ↔ detector.eventually y) := by
  have a := end_eq (k:=k) m
  obtain ⟨u,f,_⟩ := alternate p m b (show t<count k m by unfold count;omega) v
  refine ⟨u,f,?_⟩
  dsimp only
  rw [active p m b t g]
  exact rerouted p m b t v h

theorem rescheduled (h : t≤endCycle k m)
    (g : Halts (Two.step (machine p)) (Two.stopped (machine p)) (candidate p m t v)) :
    let y := edited p m b t v
    let d := 209*count k m+26-t
    detector.fires (run y d) ∧ ∀ i<d, ¬detector.fires (run y i) := by
  have w := edit p m b t v h
  have f : 8*(suffix p m t).length≤focus k m := by rw [suffix,length,focus];omega
  have u := (w.live.event f).mp (w.complete.mp g)
  have a := w.live.first f u
  rw [arrival,suffix,length,Stop.alarm,focus,
    show count k m-t+26*(8*count k m+1)=209*count k m+26-t by
      have := Nat.le_trans h (through (k:=k) m)
      omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
