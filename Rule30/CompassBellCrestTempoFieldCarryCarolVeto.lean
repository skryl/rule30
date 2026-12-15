import Rule30.CompassBellCrestTempoFieldCarryCarolMarker

/-! After any wrong assignment the clock stays on phase forever, regardless of later slots. An arbitrary remote suffix is admitted by the lock certificate. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (Input key lock splice)
open Watched.Control.Seven.Edge.Sound (face beat alarmBit normal period ordinary alarmBit_iff)

variable {j i : Nat} {x y : Row} {w : Input}

theorem lockBound (w : Input) : lock w≤1326 := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem Band.off (a : Band x j true) (h : w≠key) : Canal.Off (assigned x j w) (place j) := by
  have u := (Canal.Chime.checked w).resolve_left h
  exact Beacon.hold u ((a.post w).trim (by have := lockBound w;omega))

theorem stopped {p : Nat} (a : Lower y (place j) p) (q : Canal.Off y (place j))
    (t : Nat) : Lower (run y t) (place j) (p+t) := by
  induction t with
  | zero => exact a
  | succ t ih => exact ih.next (by simpa using q 0 t)

theorem Band.steady (a : Band x j true) {k : Nat} (l : k≤182)
    (p : Lower y (place j) k) (q : Canal.Off y (place j)) (t : Nat) :
    face (splice x (time j+k) y t)=beat t := by
  rw [splice]
  split
  · exact a.report.before _ (by unfold date;omega)
  apply normal
  have u := Canal.Fork.westward (stopped p q (t-(time j+k))) (distance j)
  rw [show place j-41*↑(distance j)=0 by rw [←position];unfold Canal.site;omega] at u
  apply u.phase
  unfold distance time epoch rank at *
  omega

theorem Band.silent (a : Band x j true) (h : w≠key) (t : Nat) :
    face (history x j w t)=beat t :=
  a.steady (by decide : 170≤182) (((a.post w).trim (by omega)).copy (Canal.lower _ _ _))
    (a.off h) t

theorem Band.all (a : Band x j true) (w : Input) :
    ((∃t,alarmBit.fires (history x j w t)) ↔ w=key) ∧
    ((∃t,history x j w (t+13) 0≠history x j w t 0) ↔ w=key) := by
  by_cases h : w=key
  · rw [h,a.ordinary]
    exact ⟨iff_of_true ⟨_,a.report.first.1⟩ rfl,iff_of_true a.report.failed rfl⟩
  refine ⟨iff_of_false ?_ h,iff_of_false ?_ h⟩
  · rintro ⟨t,g⟩
    exact Watched.Control.Seven.Edge.Sound.ordinary _ ((a.silent h t).symm.trans ((alarmBit_iff _).mp g))
  rintro ⟨t,g⟩
  apply g
  exact congrArg (fun x => x.2.2.2)
    ((a.silent h (t+13)).trans ((period _).trans (a.silent h t).symm))

end Rule30.ForwardLoom.Carol
