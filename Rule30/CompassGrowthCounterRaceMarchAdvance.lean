import Rule30.CompassGrowthCounterRaceMarchEast

/-!
The one-site injection starts at a legal eastern zero.
It produces the two observed debit branches for one extra Y
unit. All other instruction paths share the same simulation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
open Beacon (Marker press)
open Stop (detector)

variable {z : Row} {f : Place} {c : State}

theorem forceHalf (a : Marker z 0) (q : Nat) :
    Follows .east (east q (286*q)) (press z 0) .half (east q (286*q+1)) 1 := by
  apply eastern
  rw [show pin q q=8 by unfold pin;omega]
  exact (altered a).2.1

theorem forceStop (a : Marker z 0) (q : Nat) :
    Follows .half (east q (286*q+1)) (step (press z 0)) .stop
      (steps .hold (east q (286*q+1)) 1) 1 := by
  refine ⟨.none,.hold,?_,by rw [unchanged]⟩
  simp [issue,route,raw,eastNext,show pin q q+1=9 by unfold pin;omega,(altered a).2.2.1]

theorem advanceInjected (a : Marker z 0) (q : Nat) :
    Advances (injection q) (east q (286*q)) (press z 0) :=
  ⟨1,_,forceHalf a q,.remainder a,fun u h => a.signal.2 u (by omega)⟩

theorem advanceRemainder (a : Marker z 0) (q : Nat) :
    Advances (remainder q) (east q (286*q+1)) (step (press z 0)) := by
  refine ⟨1,_,forceStop a q,.stop ⟨14,?_⟩,?_⟩
  · rw [show run (step (press z 0)) 1=run (press z 0) 2 from rfl,←run_add]
    exact a.signal.1
  intro u h
  rw [show u=0 by omega]
  exact a.signal.2 1 (by decide)

theorem At.advance (h : At c f z) (n : ¬done c) : Advances c f z := by
  cases h with
  | y a b => exact advanceY a b
  | x a b => exact advanceX a b
  | first g => exact advanceFirst g
  | collect a b => exact advanceCollect a b
  | put a b => exact advancePut a b
  | west a h l => exact advanceWest a h l
  | wy a h l => exact advanceOne a h l
  | wy2 a h l => exact advanceTwo a h l
  | east a h l => exact advanceEast a h l
  | half a h l => exact advanceHalf a h l
  | ex a h l => exact advanceEx a h l
  | ex2 a h l => exact advanceEx2 a h l
  | inject a => exact advanceInjected a _
  | remainder a => exact advanceRemainder a _
  | stop => exact False.elim (n rfl)

theorem At.finish (h : At c f z) (l : done c) : detector.eventually z := by
  rw [live] at l
  cases h with
  | stop a => exact a
  | _ => cases l

def simulation : Two.Realizes program detector where
  Rel c z := (∃ f,At c f z) ∨ (∃ x y,c=start x y ∧ z=physical x y)
  finish := by
    rintro c z (⟨_,a⟩|⟨x,y,rfl,rfl⟩) l
    · exact a.finish l
    cases l
  advance := by
    rintro c z (⟨_,a⟩|⟨x,y,rfl,rfl⟩) l
    · obtain ⟨k,f,o,g,b⟩ := a.advance l
      exact ⟨k,o.timing.1,.inl ⟨f,g⟩,b⟩
    obtain ⟨k,f,_,g,b⟩ := (begins x y).advance l
    refine ⟨25+k,by omega,.inl ⟨f,by rw [run_add];exact g⟩,?_⟩
    intro t h
    by_cases e : t<25
    · exact silent (by unfold testY;omega)
    rw [show t=25+(t-25) by omega,run_add]
    exact b _ (by omega)

theorem launch (x y : Nat) : simulation.Rel (start x y) (code.row (input x y)) :=
  .inr ⟨x,y,rfl,encoded x y⟩

theorem realizes (x y : Nat) :
    Halts single done (start x y) ↔ detector.eventually (code.row (input x y)) :=
  simulation.correct (launch x y)

theorem outcome (x y : Nat) :
    Halts single done (start x y) ↔ y≤x := by
  rw [realizes,encoded,physical,verdict]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
