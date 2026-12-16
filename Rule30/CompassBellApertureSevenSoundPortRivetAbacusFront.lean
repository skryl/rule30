import Rule30.CompassBellApertureSevenSoundPortRivetAbacusGuard

/-! The origin is a legal Reef entrance at the last command,
for either way an active flag could have arrived. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Ballot
open Tally (Data unequal)
open Compass.Pulse (Word)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000
set_option Elab.async false

variable {x : Row} {g u : Bool} {p : Data} {w : Word} {f : Flips}

theorem Hot.contact (h : Hot x 0) : run x 155 1=false := by
  obtain ⟨z,a,rfl⟩ := h
  have q := (a.pulse.arrival 1).2
  rw [show (0:Int)+82-41*↑(1:Nat)=41 by decide] at q
  have r := Prime.sample (w:=6) (m:=4) (i:=126) q (by decide) (by decide +kernel)
  rw [←run_add]
  rw [←run_add] at r
  exact (r 0 (by decide)).symm

theorem Cold.contact (h : Cold x 0) : run (flip x 0) 155 1=false := by
  have r : Has (flip x 0) (0+1) 494 (changed >>> 123) := by
    intro i l
    rw [Nat.testBit_shiftRight,editAt h.field _ (by omega)]
    congr 1;omega
  have q : Gate.toward 155 9 (changed >>> 123) (Gate.advance 155 9 (changed >>> 123))=true ∧
      (Gate.advance 155 9 (changed >>> 123)).testBit 0=false := by decide +kernel
  exact ((matchAt (flipLower h.lower) r).play q.1 (by decide)).2.read
    (j:=0) (by decide) |>.trans q.2

theorem Armed.front (h : Armed x 0 g) (q : (g ^^ u)=true) :
    run (action x 0 u) 155 1=false := by
  cases g <;> cases u
  · contradiction
  · exact Cold.contact h
  · exact Hot.contact h
  contradiction

theorem Install.front (h : Install x p w) (v : Good w.length)
    (q : parity (unequal p) f (w.length+1)=true) :
    run (chosenRow x w.length f w.length) 155 1=false := by
  have r := h.armed v f (Nat.le_refl w.length)
  rw [(last v).2] at r
  rw [chosenRow,(last v).2]
  exact r.front q

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
