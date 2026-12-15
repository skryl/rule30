import Rule30.CompassBellCrestRibbonUnique

/-!
Fixed-site detection for every binary tape of the three-phase
program (1, 1, 01). Empty tapes are silent. This is a special
table whose pre-mark behavior has a finite-state description.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare (first)
open Queue.Flare.Relay (target atStep Active program)
open Relay (sampleTape FirstMark alarm alarmTime)

theorem dark {w : Word} (q : Safe w) : ¬alarm.eventually (code.row w) := by
  intro g
  obtain ⟨j,h⟩ := (localized w).mp g
  exact q j h

theorem empty : ¬alarm.eventually (code.row []) := dark safeNil

theorem separated :
    first (code.row [false,true,false,true]) 40 ∧
    ¬alarm.eventually (code.row [false,false,true,true]) := by
  refine ⟨(exact ..).mpr ⟨_,front false [false,true],rfl⟩,dark ?_⟩
  exact fun j => (Relay.endless [] true (by intro i;cases i <;> simp) j).2

theorem range (m : Nat) :
    let w := sampleTape m
    (∀ i, (w i).length=3*(m+1)+1) ∧
    (∀ i≤m+1, FirstMark (w i) (3*(m+1+i)+1) ∧
      first (code.row (w i)) (40+286*(m+1+i))) ∧
    (∀ j,Active (atStep (w (m+2)) j)) ∧ ¬alarm.eventually (code.row (w (m+2))) := by
  have h := (Relay.noChoice m).1
  refine ⟨Relay.sameLength m,?_,h,dark (fun j => (h j).2)⟩
  intro i l
  have q := (Relay.firstChoice m i l).1
  exact ⟨q,(exact ..).mpr ⟨_,q,by unfold alarmTime;omega⟩⟩

theorem certificate :
    ∃ e : Encoding, ∃ d : Detector, ∃ s : Simulation (@CTS.next program) target.marked d,
      (∀ w, s.Rel (CTS.initial program w) (e.row w)) ∧
      (∀ {a b x}, s.Rel a x → s.Rel b x → a=b) ∧
      (∀ w, d.eventually (e.row w) ↔ Halts CTS.next target.marked (CTS.initial program w)) :=
  ⟨code,alarm,sim,initial,fun a b => functional a b,localized⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
