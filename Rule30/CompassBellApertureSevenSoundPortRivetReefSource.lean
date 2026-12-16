import Rule30.CompassBellApertureSevenSoundPortRivetReefVerdict
import Rule30.WatchHeadCanalMeterThirteenSource

/-! A genuine generated mark drives the same comparison after
arbitrarily many quiet rounds. Only the sender is translated.
The phase-eight receiver and its entire western half stay fixed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef
open Meter.Thirteen

def distance (n : Nat) := 8+13*n
def rounds (n : Nat) := 190+129*n
def transit (n : Nat) := 1441+129*(distance n-1)
def board (n : Nat) (a : Bool) := Anthem.board (distance n) a

variable {x : Row} (n : Nat)

theorem normal (h : Lower x 41 7) : Fresh x := by
  have z : ground 7 40=false ∧ ground 7 39=false ∧ ground 7 38=false := by decide +kernel
  have a : x 1=false := (h 40).trans z.1
  have b : x 2=false := (h 39).trans z.2.1
  have c : x 3=false := (h 38).trans z.2.2
  exact ⟨⟨h.west,a,by simp [c]⟩,by simp [b]⟩

theorem ready (a : Bool) : Fresh (board n a) := by
  have d : Lower (board n a) (site (distance n)) 0 := lower _ _ _
  have m := Fork.westward d (distance n-1)
  rw [show site (distance n)-41*↑(distance n-1:Nat)=41 by unfold site distance;omega] at m
  exact normal (m.phase (by unfold distance;omega))

theorem permanent : Quiet (board n false) ∧ Steady (board n false) := by
  rcases (ready n false).toReady.cases with a|⟨j,_,v⟩
  · exact a
  have e := Anthem.negative (distance n) (distance n) (13*j+3)
  rw [site,Int.sub_self] at e
  exact False.elim (e v.arrival.1)

theorem approaching : Pulse (run (board n true) (transit n)) 41 := by
  have a := Anthem.packet (distance n)
  have p := (deliver a.1 a.2 (distance n-1)).2
  rw [show site (distance n)-41*↑(distance n-1:Nat)=41 by unfold site distance;omega] at p
  exact p

theorem active : Trigger (board n true) (rounds n) ∧ Loss (board n true) (rounds n) := by
  have a := Anthem.packet (distance n)
  have p := (deliver a.1 a.2 (distance n)).1
  rw [site,Int.sub_self,show 1441+129*distance n=13*rounds n+3 by
    unfold distance rounds;omega] at p
  have h := (ready n true).toReady
  have e := h.receives.mp p
  exact ⟨e,h.loss e⟩

theorem single :
    Sentry.flip (board n true) (site (distance n)+49)=board n false :=
  (Anthem.inputBit _).2.2

theorem natural (a : Bool) :
    (Sound.alarmBit.eventually (board n a) ↔ Anthem.marked a) ∧
    ((∃t,warn (run (board n a) t)=true) ↔ Anthem.marked a) ∧
    (Binary.Report (Anthem.sender (distance n) a) Anthem.shape 1 1 0 ↔ Anthem.marked a) := by
  have g := (ready n a).toReady.verdict.1
  have m : Sound.alarmBit.eventually (board n a) ↔ Anthem.marked a := by
    rw [Anthem.tag]
    cases a with
    | false =>
      exact iff_of_false (fun ⟨t,r⟩=>((permanent n).2.1 t).1.silent r) Bool.false_ne_true
    | true => exact iff_of_true ⟨_,(active n).2.fires⟩ rfl
  exact ⟨m,g.trans m,by rw [Anthem.tag];exact Anthem.start _ _⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
