import Rule30.CompassBellCrestTempoFieldCarryCoda

/-! The finite installation agrees with its uncut counterpart through all
input turns and the first 121715 samples of the final return column. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)


open Two.Feedback.Five
open Fir (view)

def reach (n : Nat) := Recur.anchor n+121714
def span (n : Nat) := period*n+139618

variable {m : Menu} {j n k t : Nat} {x y : Row} {s : Bool}

theorem terminal (y : Row) : Pins Oak.terminal 121737 (Oak.drive.make y) := by
  let z := fun i => if i<0 then Oak.drive.make y i else true
  have g : Recur.Guard z (Oak.drive.make y) false := ⟨fun _ l => if_pos l,rfl,rfl⟩
  intro i lo hi
  have p := g.armed.feed.1 (i+Rearm.pin 1) (by unfold Rearm.pin Rearm.stop;omega) (by omega)
  rw [view,show -Rearm.pin 1+(i+Rearm.pin 1)=i by omega] at p
  exact p.symm.trans (if_pos hi)

theorem pins (m : Menu) (j n : Nat) :
    Pins (build m j n) (span n) (Choral.ground m j) := by
  induction n generalizing j with
  | zero =>
    have h := Choral.preserve (b:=m j) (terminal (Choral.ground m (j+1)))
    have g : Choral.Loaded m j (Choral.ground m j) := fun _ _ => rfl
    exact fun _ l p => (h _ l p).trans (g.covered _ p).symm
  | succ n ih =>
    have h := (Choral.turn (m j)).preserve (ih (j+1))
    rw [(Choral.duration _).2,show period+span n=span (n+1) by unfold span period;omega] at h
    intro i lo hi
    exact (h i lo hi).trans (Guarded.supply (Choral.stream m) j _ hi).symm

theorem ready (m : Menu) (n : Nat) :
    Lilt.agree (start m n) (Choral.initial m false) (-↑(span n)) := by
  intro i lo
  by_cases h : i<0
  · rw [(prepared _ _).1 _ h,(Choral.activated _ _).1 _ h]
    exact pins _ _ _ _ lo h
  simp [start,Choral.initial,Guarded.seed,h]
  omega


theorem column (m : Menu) (l : t≤reach n) :
    Ping.atSite (run (start m n)) t=Ping.atSite (run (Choral.initial m false)) t := by
  apply (ready m n).run t
  unfold reach Recur.anchor at l
  unfold span Oak.station
  omega

theorem traced (m : Menu) (e f : Bool) (p : k≤n) (l : t≤reach n) :
    Ping.atSite (Tap.trace (start m n) k e f) t=
      Ping.atSite (Tap.trace (Choral.initial m false) k e f) t := by
  apply (ready m n).trace k t e f (by unfold span period;omega)
  unfold reach Recur.anchor at l
  unfold span Oak.station
  omega

theorem contact (m : Menu) (p : k≤n) :
    Contacts (run (start m n) (period*k+8614)) (-8614)
      (Recur.state m false k) (m k) := by
  apply Carry.contacts
  have h := (Choral.activated m false).1.aperture k
  rw [(Choral.activated _ _).2] at h
  intro i l
  exact ((ready m n).run _ _ (by unfold span period;omega)).trans (h i l)

theorem raw (m : Menu) (p : k≤n) :
    Choral.raw (start m n) k=Choral.raw (Choral.initial m false) k := by
  have e : Recur.gate (start m n) k 0=Recur.gate (Choral.initial m false) k 0 :=
    (ready m n).run _ _ (by unfold span period;omega)
  rw [Choral.raw,Choral.raw,Choral.second,Choral.second,e]
  exact (ready m n).run _ _ (by have := Carry.date (Recur.gate (Choral.initial m false) k 0)
                                unfold span period;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
