import Rule30.CompassBellApertureSevenSoundPortRivetReefPatch
import Rule30.CompassBellApertureSevenSoundPortRivetReefVertical
import Rule30.CompassBellApertureSevenSoundPortRivetReefPair
import Rule30.CompassBellApertureSevenSoundPortRivetReefBoundary

/-! The one-site vertical word and first lost high are both
exact for this two-branch sender. Transport can take arbitrarily
many laps, with all contact cells sampled on the unedited orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef
open Meter.Thirteen

theorem vertical (n : Nat) (a : Bool) :
    (∃t,Meter.Thirteen.alarm (run (board n a)) t) ↔ Anthem.marked a :=
  ((ready n a).toReady.all).trans (natural n a).1

theorem silentEdit (n t : Nat) : ¬Meter.Thirteen.alarm (history n) t :=
  dormant (fun i _ => (untouched n i).1 11)

theorem complete (n : Nat) :
    let x:=board n true
    Write (row x (rounds n)) true ∧
      FirstAt (Meter.Thirteen.alarm (run x)) (13*rounds n+23) ∧
      tape (run x (13*rounds n+23))=[] := by
  have h := (ready n true).toReady
  obtain ⟨q,m⟩ := active n
  have e := (h.renew q.1).2.write
  rw [q.2] at e
  exact ⟨e,h.vertical m⟩

theorem arbitrarilyLate (k : Nat) :
    ∃n,k<rounds n ∧ Trigger (board n true) (rounds n) ∧
      Loss (board n true) (rounds n) ∧
      Quiet (board n false) ∧ Steady (board n false) :=
  ⟨k,by unfold rounds;omega,(active k).1,(active k).2,permanent k⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
