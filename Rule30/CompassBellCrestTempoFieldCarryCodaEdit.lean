import Rule30.CompassBellCrestTempoFieldCarryCodaTrace

/-! For the fixed Encoding an edit of either physical comparison tap changes
exactly one digit alarm over the whole infinite trace. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)


variable {w : Word} {m : Menu} {k i n j t : Nat} {e f : Bool}

theorem activeEdit (m : Menu) (k j : Nat) (e f : Bool) :
    active (Tap.trace (Choral.initial m false) k e f) (pulse j) := by
  by_cases p : j≤k
  · have l := (Choral.activated m false).1
    rw [active,Ping.atSite,Ping.atSite,
      Echo.unchanged l k e f (by unfold pulse Recur.anchor period;omega),
      Echo.unchanged l k e f (by unfold pulse Recur.anchor period;omega)]
    simpa only [active,Ping.atSite] using openAt l j
  have q := Echo.changes m k e f
  rw [active,Ping.atSite,Ping.atSite,
    Lilt.future q (by unfold pulse Recur.anchor period;omega),
    Lilt.future q (by unfold pulse Recur.anchor period;omega)]
  simpa only [active,Ping.atSite] using openAt (Choral.activated (Echo.change m k e f) false).1 j

def trial (w : Word) (d i : Nat) (e f : Bool) :=
  Tap.trace ((code d).row w) (Duet.index i) e f

theorem alarms (p : i<(Duet.data w).length) (d t : Nat) (e f : Bool) :
    reports (trial w d i e f) t ↔
      Duet.alarm (Tap.trace (Duet.row w) (Duet.index i) e f) t := by
  have l : Duet.index i<last w d := by unfold Duet.index last;omega
  rw [trial,launch,(edits _ _ _ l).events,reports]
  constructor
  · exact fun z => z.2.1
  intro h
  obtain ⟨j,rfl,g⟩ := (Duet.alarms _ _ _ _ _ _).mp h
  have b : j<(Duet.data w).length := by
    by_cases a : j=i
    · rwa [a]
    rw [Echo.change,if_neg a] at g
    exact Duet.below _ g
  refine ⟨(during _ _).mpr ?_,h,activeEdit _ _ _ _ _⟩
  unfold last Duet.index
  omega

theorem toggle (p : i<(Duet.data w).length) (d t : Nat) (e f : Bool) :
    (¬(reports (trial w d i e f) t ↔ reports (run ((code d).row w)) t)) ↔
      t=Duet.stamp i ∧ e≠f := by
  rw [alarms p,events]
  exact Duet.toggle _ _ _ _ _ _

theorem later (d : Nat) (l : Duet.index i<k) (g : k≤last w d) (e f : Bool) :
    Contacts (trial w d i e f (period*k+8614)) (-8614)
      (Recur.flip (Chime.current (Duet.tape (Duet.data w)) k) e f)
      (Chime.menu (Duet.tape (Duet.data w)) k) := by
  rw [trial,launch,Chime.current,Duet.menu]
  exact renewed _ _ _ l g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
