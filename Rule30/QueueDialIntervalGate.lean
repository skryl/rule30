import Rule30.QueueDialIntervalWindow

/-! A continuous five-zero test at site 73. Changing only the gate bit also selects either outcome on the site-zero diagnostic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open TrackReturn (bisect finds)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Device
variable (a : Device)
def hears := Welcome.seen a.seed

private theorem rawPlate (q : Clock) (k t r : Nat) (e : q.P=2^r) :
    (Landing.clock q k t 0 r e).x=Solo.Gate.stage t 0 (Landing.source q k t 0) := rfl

theorem stage : a.seed=Solo.Gate.stage a.ticks 0 a.line :=
  rawPlate a.base a.index a.ticks a.level a.power

theorem delivered (h : a.active) : run a.line a.ticks a.site=(!vote a.x) := by
  have z := a.late h
  rw [stage] at z
  exact (Solo.Gate.ready _ _ _).cell.symm.trans z

theorem gate (h : a.active) :
    (a.hears ↔ vote a.x=true) ∧
    (a.hears → Welcome.Arrival a.seed (Welcome.arrival a.ticks 0)) ∧
    (¬a.hears → Welcome.quiet a.seed) := by
  rw [hears,a.stage]
  have z := Welcome.selected a.line a.ticks 0
  refine ⟨z.2.2.1.trans ?_,z.2.2.2⟩
  rw [←site,a.delivered h];simp

theorem west (b : Device) (e : a.ticks=b.ticks) :
    ∀i<a.site,run a.seed a.ticks i=run b.seed b.ticks i := by
  intro i l
  unfold site at l
  rw [a.stage,b.stage,Solo.Gate.restore,Solo.Gate.restore,←e,
    Solo.Gate.dock,Solo.Gate.dock,if_pos l,if_pos l]

private theorem changeAt (v : Row) (t : Nat) (b : Bool) :
    let y := TrackSync.changed (Solo.Gate.stage t 0 v) t (port t 0) b
    Solo.Gate.Verdict (fun s => y s 0) t 0 b := by
  let j := port t 0
  let x := Solo.Gate.stage t 0 v
  let y := TrackSync.changed x t j b
  have r := Solo.Gate.ready t 0 v
  apply Solo.Gate.result (y:=y)
  · change Solo.Gate.Ready (TrackSync.changed x t j b t) j b
    rw [TrackSync.changed,if_neg (by omega),Nat.sub_self,run]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [TrackSync.replace,if_neg (by omega)]
      exact r.lower i hi
    · intro i hi
      rw [TrackSync.replace,if_neg (by omega)]
      exact r.patch i hi
    rw [TrackSync.replace,if_pos rfl]
  · intro i l
    unfold y TrackSync.changed
    rw [if_pos l]
    exact Solo.Gate.preceding t 0 v i l
  intro i
  unfold y TrackSync.changed
  rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,Nat.sub_self,run]

theorem intervention (b : Bool) :
    Solo.Gate.Verdict (fun s => TrackSync.changed a.seed a.ticks a.site b s 0) a.ticks 0 b := by
  rw [stage,site];exact changeAt a.line a.ticks b

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
