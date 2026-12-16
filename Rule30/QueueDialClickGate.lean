import Rule30.QueueDialClickWindow

/-! A single fixed station at 73 listens on every ordinary tick. A separate edit at the receiver selects either site-zero verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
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
open Center.Reverse (word)
open Flare.Focus (aged location)
set_option Elab.async false

namespace Device
variable (a : Device)
def hears := Welcome.seen a.seed

theorem delivered (h : a.active) : run a.line a.ticks a.site=(!a.verdict) := by
  have z := a.late h
  rw [stage] at z
  exact (Solo.Gate.ready _ _ _).cell.symm.trans z

theorem gate (h : a.active) :
    (a.hears ↔ a.verdict=true) ∧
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

def stop (a : Device) := a.panel.d+↑a.rail.length

def code (f : Word → Device) : Encoding where
  left := ⟨List.ofFn fun i : Fin 137 => Quick.Seven.Library.Steer.base (-1-↑i.val),
    by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start _ := 0
  data w := TrackSignal.Span.patch 0 (stop (f w)) (f w).seed

theorem encoded (f : Word → Device) (w : Word) :
    (code f).row w=(f w).seed := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i e
    have l := (Solo.Gate.length (f w).ticks 0).2.1
    rw [(f w).stage,Solo.Gate.lower _ _ _ _ (by omega)]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    unfold Quick.Seven.Library.Steer.wall Quick.Seven.Library.Steer.base
    congr 2;omega
  split
  · simp only [TrackSignal.Span.patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (0:Int)+↑(i-0).toNat=i by omega]
  rename_i e
  simp only [TrackSignal.Span.patch,List.length_ofFn] at e
  rw [(f w).boundary _ (by unfold stop at e;omega)]
  simp [Watched.code,Period.read]


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
