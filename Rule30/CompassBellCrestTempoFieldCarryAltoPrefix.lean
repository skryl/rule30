import Rule30.CompassBellCrestTempoFieldCarryAltoCode

/-! The finite input retains the entire sequence of original Queue contacts and the same stationary samples up to the last turn. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


open Choral
open Two.Feedback.Five
def span (n : Nat) := period*n+17881

variable {m : Menu} {j n k t : Nat} {x y : Row} {s : Bool}

theorem short (y : Row) : Pins terminal 0 (Oak.drive.make y) := by
  intro i lo hi;omega

theorem pins (m : Menu) (j n : Nat) :
    Pins (build m j n) (span n) (Choral.ground m j) := by
  induction n generalizing j with
  | zero =>
    have h := Choral.preserve (b:=m j) (short (Choral.ground m (j+1)))
    have g : Choral.Loaded m j (Choral.ground m j) := fun _ _ => rfl
    exact fun _ l p => (h _ l p).trans (g.covered _ p).symm
  | succ n ih =>
    have h := (Choral.turn (m j)).preserve (ih (j+1))
    rw [(Choral.duration _).2,show period+span n=span (n+1) by unfold span period;omega] at h
    intro i lo hi
    exact (h i lo hi).trans (Guarded.supply (Choral.stream m) j _ hi).symm

theorem agrees (m : Menu) (n : Nat) :
    Lilt.agree (start m n) (Choral.initial m false) (-↑(span n)) := by
  intro i lo
  by_cases h : i<0
  · rw [(prepared _ _).1 _ h,(Choral.activated _ _).1 _ h]
    exact pins _ _ _ _ lo h
  simp [start,Choral.initial,Guarded.seed,h]
  omega


theorem column (m : Menu) (l : t+23≤Recur.anchor n) :
    Ping.atSite (run (start m n)) t=Ping.atSite (run (Choral.initial m false)) t := by
  apply (agrees m n).run t
  unfold Recur.anchor at l
  unfold span Oak.station
  omega

theorem traced (m : Menu) (e f : Bool) (p : k≤n) (l : t+23≤Recur.anchor n) :
    Ping.atSite (Tap.trace (start m n) k e f) t=
      Ping.atSite (Tap.trace (Choral.initial m false) k e f) t := by
  apply (agrees m n).trace k t e f (by unfold span period;omega)
  unfold Recur.anchor at l
  unfold span Oak.station
  omega

theorem contact (m : Menu) (p : k≤n) :
    Contacts (run (start m n) (period*k+8614)) (-8614)
      (Recur.state m false k) (m k) := by
  apply Carry.contacts
  have h := (Choral.activated m false).1.aperture k
  rw [(Choral.activated _ _).2] at h
  intro i l
  exact ((agrees m n).run _ _ (by unfold span period;omega)).trans (h i l)

theorem raw (m : Menu) (p : k≤n) :
    Choral.raw (start m n) k=Choral.raw (Choral.initial m false) k := by
  have e : Recur.gate (start m n) k 0=Recur.gate (Choral.initial m false) k 0 :=
    (agrees m n).run _ _ (by unfold span period;omega)
  rw [Choral.raw,Choral.raw,Choral.second,Choral.second,e]
  exact (agrees m n).run _ _ (by have := Carry.date (Recur.gate (Choral.initial m false) k 0);unfold span period;omega)

theorem live (w : Word) (k : Nat) (l : k≤Coda.last w 1) :
    Contacts (run (code.row w) (period*k+8614)) (-8614)
      (Chime.current (Duet.tape (Duet.data w)) k) (Chime.menu (Duet.tape (Duet.data w)) k) := by
  rw [launch,row,Chime.current,Duet.menu]
  exact contact _ l

theorem marked (w : Word) (k : Nat) (l : k≤Coda.last w 1) :
    Choral.raw (code.row w) k=true ↔
      Chime.target.marked (Chime.go (Duet.entry w) (Chime.date (Duet.tape (Duet.data w)) k+1)) := by
  rw [launch,row,raw _ l]
  exact (Duet.visits w k).2.2.2.2.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
