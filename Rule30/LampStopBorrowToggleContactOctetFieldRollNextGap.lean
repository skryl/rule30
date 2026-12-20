import Rule30.LampStopBorrowToggleContactOctetFieldRollNextSeat

/-!
Every ordinary tick in the transition interval is quiet on
the nonfiring input. There is no clock enable on the detector.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 20000

open Rule30.LampStop.Borrow

private theorem first : ∀c : Bool,∀r : Fin 81,0<r.val →
    (Packet.evolve (top c) r.val >>> (81-r.val))%2^16≠0x3ba7 := by decide +kernel
private theorem second : ∀c s : Bool,∀r : Fin 81,
    (Packet.evolve (span c s) r.val >>> (81-r.val))%2^15≠Probe.marker >>> 13 := by decide +kernel

variable {v x : Row} {s c : Bool} {k r t : Nat}

private theorem left (h : Has x 0 224 (top c)) (p : 0<r) (l : r<81) :
    ¬gate (Rule30.run x r) := by
  intro g
  apply first c ⟨r,l⟩ p
  have e := Dial.advance (b:=81-r+16) h r (by omega)
  apply slice e _ (Nat.le_refl _) (by decide)
  intro i a
  rw [frame,show (0:Int)+↑(81-r:Nat)+↑i+↑r=81+↑i by omega]
  exact g.2.2.2 i a

private theorem right (h : Has x (-24) 248 (span c s)) (l : r<81) :
    ¬watch (Rule30.run x r) := by
  intro g
  apply second c s ⟨r,l⟩
  have e := Dial.advance (b:=81-r+15) h r (by omega)
  apply slice e _ (Nat.le_refl _) (by decide)
  intro i a
  have z := (watching _).mp g ⟨13+i,by omega⟩
  rw [Nat.testBit_shiftRight,frame,show (-24:Int)+↑(81-r:Nat)+↑i+↑r=44+↑(13+i:Nat) by omega]
  exact z.symm

theorem gap (c : Bool) (k : Nat) (a : Header v s) (l : t<date c k+81) :
    ¬alarm (Rule30.run (route c k v c c) t) := by
  by_cases u : t<date c k
  · exact quiet _ _ _ _ _ u
  by_cases g : t=date c k
  · rw [g,route,arrives (ready _ _ _)]
    cases c <;> decide
  let r := t-date c k
  have z : t=date c k+r := by unfold r;omega
  rw [z,run_add]
  rintro (h|h)
  · exact left (launch (ready c k v) c k) (by unfold r;omega) (by unfold r;omega) h
  exact right (bridge c k a) (by omega) h

theorem turn (c x y : Bool) (k : Nat) (v : Row) :
    alarm (Rule30.run (route c k v x y) (date c k)) ↔ pick c x y=false :=
  arrives (ready c k v) c x y k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
