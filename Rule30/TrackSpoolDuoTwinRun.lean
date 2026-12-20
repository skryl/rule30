import Rule30.TrackSpoolDuoTwinBell

/-! The complete arbitrary-instruction tape and a single
stationary end-of-instruction alarm on the same Rule 30 orbit.
The tape has a moving, externally scheduled reader. The detector
is independent, and its all-time specification includes inputs
that are already stopped at initialization. -/
namespace Rule30.TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  {w : List (Twin.Cell (Fin n))}

def date (m : Nat) := Bank.date (2*m)

theorem stopped (e : Twin.Holds s w) (l : Two.stopped p s) (t : Nat) :
    detector.fires (run (row p w) t) ↔ t=date w.length := by
  let c := Twin.controller p
  have d := Bank.openFires (x:=row p w) Bank.zero (Bank.both c w) (alarm p w)
    (by rw [Bank.short];exact west p w) t
  have a := (terminal p s e).mpr l
  obtain ⟨y,v,rfl⟩ := List.exists_cons_of_ne_nil (Twin.occupied e)
  change (Twin.controller p).kind y=.halt at a
  rw [d,Bank.short]
  simp [alarm,Bank.testHead,Bank.stop,a,date]

theorem decrement (e : Twin.Holds s w) (h : Twin.mode (p s.pc)=.prefix) (t : Nat) :
    detector.fires (run (row p w) t) ↔ t=date w.length ∧ Two.stopped p (Two.step p s) := by
  have a := (kind p s e).trans h
  have l : ¬Two.stopped p s := fun q =>
    (show Track.Kind.prefix≠.halt by decide) (a.symm.trans ((terminal p s e).mpr q))
  have safe := (Twin.simulation p s w e).1
  have g : Ready (Twin.controller p) w := safe 0 (Twin.occupied e)
  have r := readyNext (Twin.symbols n) _ (Twin.nonempty p)
    (Track.initial (Twin.occupied e)) g (by rw [a];decide) safe
  have d := Bank.openDetector (Twin.controller p) (Twin.nonempty p)
    (Twin.symbols n) g (fun _ => r) (down p s e h) t
  have b := (Twin.instruction p s w e l).1
  rw [Twin.advance,a,if_pos rfl] at b
  rw [d,Bank.Halt2,a,(second p s e h).1,terminal p (Two.step p s) b]
  simp [date]

theorem fires (e : Twin.Holds s w) (t : Nat) :
    detector.fires (run (row p w) t) ↔ t=date w.length ∧ Two.stopped p (Two.step p s) := by
  by_cases l : Two.stopped p s
  · have h : Two.stopped p (Two.step p s) := by
      rw [show Two.step p s=s from Two.fixed l 1];exact l
    rw [stopped p s e l,iff_true_intro h,and_true]
  have a : Twin.mode (p s.pc)=.localStep ∨ Twin.mode (p s.pc)=.prefix := by
    unfold Two.stopped at l
    cases z : p s.pc <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  rcases a with k|k
  · exact up p s e k t
  exact decrement p s e k t

theorem runOne (e : Twin.Holds s w) (l : ¬Two.stopped p s) :
    let P := Twin.payload p
    let k := Twin.duration p s
    let f := tape p w
    let v := Twin.advance p w
    f 0=(Twin.symbols n).input (Twin.controller p) w ∧
    iterateSource CTS.next (Switch.source P (f 0)) (pops P f k)=Switch.source P (f k) ∧
    Forecast.Front (Twin.symbols n) (Twin.controller p) v (f k) ∧
    Twin.Holds (Two.step p s) v ∧
    Twin.read v=some (Two.step p s) ∧
    v.length=w.length+Twin.Live.delta p s ∧
    (∀t,detector.fires (run (row p w) t) ↔ t=date w.length ∧ Two.stopped p (Two.step p s)) := by
  obtain ⟨a,b,c,d,f,g⟩ := instruction p s (east p w) e l
  exact ⟨a,b,c,d,f,g,fires p s e⟩

end Rule30.TrackSpool.Duo.Twins
