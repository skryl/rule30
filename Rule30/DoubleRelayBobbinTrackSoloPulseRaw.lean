import Rule30.DoubleRelayBobbinTrackSoloPulseSource

/-! One raw cell at a fixed site is high precisely on the halting branch. The literal voltage is the first generated head. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace PulseLatch
open Drift (pack)
open Locator.Probe (east beginAt begin_iff)
open Retry.Sparse (emission)

open Retry.Sparse (seat)

theorem at_site (u : Word) (b : Bool) :
    run (install u b) (tickAt u b) 0=(!b) := by
  have l : Queue.launch 0 (input b)+Moor.delay (label u) (input b)=
      residue b+2^8*(128+1024*pack u) := by
    rw [Queue.formula,Moor.delay,address]
    cases b <;> simp [residue,input,Queue.body,Bool.toNat] <;> omega
  have z : (Queue.panel p).tap 8< -33 := by
    rw [←tap]
    exact (Queue.panel p).decreasing (by decide)
  have e : Ruler.frame ((Queue.panel p).stream (residue b+2^8*(128+1024*pack u))) 44 (-33)=
      (!b) := by
    apply Eq.trans _ (cells b)
    exact Ruler.same (fun i h => (Queue.panel p).periodic _ _ _ i (by omega)) _ _ (Int.le_refl _)
  rw [tickAt,←(align u b).1,run_add,install,Moor.board,Moor.release,Drift.stream,l]
  have y : seat (east p) ((Queue.panel p).stream (residue b+2^8*(128+1024*pack u)))=
      Origin.place ((Queue.panel p).stream (residue b+2^8*(128+1024*pack u))) (-↑(east p)) := rfl
  rw [y,Origin.evolve,Origin.place,g]
  exact e

end PulseLatch

end Rule30.DoubleRelay.Bobbin.Track.Solo
