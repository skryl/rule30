import Rule30.PentaChorusBound
import Rule30.FlarePinVeto

/-! All aligned samples before a common horizon reach site two on one
fixed deadline. The individual western preparations still depend on
the appointment. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass
open Queue (launch skip limit data panel)
open Queue.Flare
open HiddenTile.Ivy.Fifo (Word line table)
open TrackOrigin (board)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool)

def deadline (H : Nat) := 28+286*(H+1)
def place (H t : Nat) : Int := 15+143*(↑H+1)-↑(t/2)
def delta (H t : Nat) (i : Int) := place H t-i
def source (H : Nat) (x : Row) (t : Nat) (i : Int) := Beam.east x (delta H t i)
def mount (H : Nat) (x : Row) (t : Nat) (i : Int) :=
  Pin.install (source H x t i) t (place H t)

structure Slot (H t : Nat) : Prop where
  range : t≤H
  phase : t%26=1

namespace Slot
variable {H t : Nat} (h : Slot H t) (x : Row) (i : Int)
include h

theorem fits : Pin.Fits t (place H t) := by
  obtain ⟨_,_⟩ := h
  unfold Pin.Fits place
  omega

theorem aligned : t+2*(place H t).toNat-3=deadline H := by
  obtain ⟨_,_⟩ := h
  unfold place deadline
  omega

omit h in
theorem cover : Pin.Port (run (mount H x t i) t) (place H t) := Pin.holds ..

omit h in
theorem retained (u : Nat) (j : Int) (g : i-↑t≤j-↑u) :
    run (mount H x t i) u (j+delta H t i)=run x u j := by
  rw [mount,Pin.rays _ _ _ _ _ (by unfold delta;omega),source,Beam.translate,Int.add_sub_cancel]

omit h in
theorem same :
    run (mount H x t i) t (place H t)=run x t i := by
  have y := retained (H:=H) (t:=t) x i t i (Int.le_refl _)
  rwa [show i+delta H t i=place H t by unfold delta;omega] at y

theorem detects : Column.detects (mount H x t i) ↔ run x t i=true := by
  rw [Pin.alarm h.fits (cover ..),same]

theorem silent (b : run x t i=false) : Column.Heartbeat.intact (mount H x t i) :=
  Pin.clock h.fits (cover ..) ((same ..).trans b)

theorem sent (b : run x t i=true) : first (mount H x t i) (deadline H+1) := by
  have y := Pin.trigger h.fits (cover x i) ((same ..).trans b)
  have z := h.aligned
  rwa [show t+2*(place H t).toNat-2=deadline H+1 by unfold deadline at *;omega] at y

theorem pulse (u : Nat) :
    Column.Heartbeat.breaks (mount H x t i) u ↔ run x t i=true ∧ deadline H=u := by
  have g := h.fits.ready (cover x i)
  rw [Column.Heartbeat.first_miss g]
  constructor
  · intro d
    have b := (h.detects x i).mp ((Column.equivalence g).mpr d.rings)
    exact ⟨b,Nat.succ.inj ((h.sent x i b).unique d)⟩
  rintro ⟨b,rfl⟩
  exact h.sent x i b

theorem flipped :
    Column.detects (DoubleRelay.Bobbin.Track.Quiet.Beam.veto (mount H x t i) t (place H t)) ↔
      ¬Column.detects (mount H x t i) := by
  have z := h.range
  have y := h.phase
  rw [Pin.listen (Pin.change (cover ..)) h.fits (by unfold place;omega),
      Quiet.Beam.veto,if_pos rfl,Pin.alarm h.fits (cover ..)]
  simp

end Slot

end Rule30.Penta.Chorus
