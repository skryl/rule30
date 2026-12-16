import Rule30.QueueVetoCarryLinks

/-! Every selected installation runs the entire untruncated Pulse
computation under one moving observer. A later positive command
need not have been the one that was sent to Vane. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Pulse (input source)
open Penta.Veil (rank readAt)
open Penta.Veil.Boot (seed)
open Rekey.Universal (deck clock)
namespace Universal

variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)
local notation "W" => input p s
local notation "S" => seed deck (input p s)

def slot := (W).length+j
def chosen := Penta.Pulse.tick (slot p s j)
def panel := Rekey.station source deck W (chosen p s j) r
def clockAt := device source deck W S (chosen p s j) r clock
def visit (k : Nat) := Reader.walk source (clockAt p s j r) ((W).length+k)
def decision (m : Nat) :=
  Reader.report (clockAt p s j r) (visit p s j r (Penta.Pulse.tick m))
def contact := Rekey.whenRaw source deck W S (chosen p s j) r
def address := Rekey.boundary source deck W S (chosen p s j) r
def due := Rekey.dueAt source deck (chosen p s j) r

theorem fit : (W).length≤chosen p s j :=
  Nat.le_trans (Nat.le_add_right _ j) (Penta.Pulse.tick_bound _)

theorem same :
    panel p s j r=Rekey.Universal.panel p s (slot p s j) r := by
  have a : (W).length≤Penta.Pulse.tick (slot p s j) := fit p s j
  rw [Rekey.Universal.panel,Rekey.prefixOf,List.take_of_length_le (Nat.le_succ_of_le a)]
  rfl

theorem prepared : Reader.Loaded (clockAt p s j r) W :=
  loads source deck W (chosen p s j) r clock (Nat.le_succ_of_le (fit p s j))

theorem startup : Reader.Flags (clockAt p s j r) (W).length :=
  flags source deck W (chosen p s j) r clock (Nat.le_succ_of_le (fit p s j))

theorem read (k : Nat) :
    let t := tick deck (readAt (visit p s j r k))
    let a := Rekey.offset source deck W S (chosen p s j) r
    run (panel p s j r) t ((clockAt p s j r).tap (rank k)+a+↑t)=
      (line source W k).head?.getD false :=
  headCell source deck W (chosen p s j) r clock (Nat.le_succ_of_le (fit p s j))
    k (Penta.Pulse.live p s k)

theorem incoming :
    deck.P*Rekey.choose source (chosen p s j) r
      (readAt (visit p s j r (chosen p s j))%Penta.Veil.period (chosen p s j))+1=
        contact p s j r :=
  selected source deck W (chosen p s j) r clock (Nat.le_succ_of_le (fit p s j))
    (Penta.Pulse.live p s _)

theorem laterThanRead :
    tick deck (readAt (visit p s j r (chosen p s j)))<contact p s j r := by
  have g := later source deck W (chosen p s j) r clock (Nat.le_succ_of_le (fit p s j))
    (Penta.Pulse.live p s _)
  rw [tick,Nat.add_comm]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left g (deck.e.positive _)) _

theorem ordered (i : Nat) :
    Reader.walk source (clockAt p s j r) i<Reader.walk source (clockAt p s j r) (i+1) :=
  Reader.increasingWalk source (clockAt p s j r) W (prepared p s j r) (startup p s j r)
    (Penta.Pulse.live p s) i

theorem flag (m : Nat) : decision p s j r m=true ↔ Penta.Chorus.flag p s m := by
  rw [decision,visit,Reader.timed _ _ _ (prepared p s j r) (startup p s j r) _
    (Penta.Pulse.live p s _),and_iff_right (show ∃z,Penta.Pulse.tick z=Penta.Pulse.tick m from ⟨m,rfl⟩)]
  rfl

theorem selectedContact :
    run (panel p s j r) (contact p s j r) (address p s j r)=decision p s j r (slot p s j) := by
  apply Bool.eq_iff_iff.mpr
  rw [flag]
  exact Rekey.fired source deck W S (chosen p s j) r clock
    (Penta.Veil.Boot.known deck W) (Penta.Pulse.live p s _)

theorem stationary (dense : Bool) :
    Chorus.reports (panel p s j r) dense ↔ decision p s j r (slot p s j)=true := by
  rw [same,Rekey.Universal.detects,flag]

theorem reversed (dense : Bool) :
    Chorus.reports (DoubleRelay.Bobbin.Track.Quiet.Beam.veto
      (panel p s j r) (contact p s j r) (address p s j r)) dense ↔
      decision p s j r (slot p s j)≠true := by
  rw [Ne,flag]
  exact Rekey.reversed source deck W S (chosen p s j) r clock
    (Penta.Veil.Boot.known deck W) (Penta.Pulse.live p s _) dense

end Universal

end Rule30.QueueVeto.Carry
