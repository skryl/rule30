import Rule30.QueueDialQuotaReceiver

/-! A single time budget covers every possible warning rank through h. No proposed trace, stopping rank or selected operand is supplied to the installer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice slide slideRun)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks)
open Copper.GuardDuet (plate core span)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open HiddenTile.Ivy.Fifo (line takeOne tick)
local notation "program" => TrackSignal.table
set_option maxRecDepth 12000
set_option maxHeartbeats 90000


def window (P w : Word) (h : Nat) := ∃j,j≤h ∧ HiddenTile.Ivy.Fifo.line (program P) w j=ten
def checked (P w : Word) (h : Nat) := flag (code P w h)
def durationAt (P w : Word) (h : Nat) := lengthAt (code P w h)

variable (P w : Word) (h : Nat)

theorem check : checked P w h=true ↔ window P w h := accepts P w h

theorem length (v : Word) (l : w.length=v.length) : (code P w h).length=(code P v h).length := by
  unfold code align
  rw [List.length_append,List.length_append,List.length_replicate,List.length_replicate,uniform _ _ l]

theorem sameTime (v : Word) (l : w.length=v.length) : durationAt P w h=durationAt P v h := by
  unfold durationAt lengthAt cost;rw [length _ _ _ _ l]

theorem time : aligned (code P w h) := multiple _

theorem warningAt (a : Track.Approaches P w) (g : 0<P.length) :
    window P (Weave.input w) h ↔
      ∃j,j≤h ∧ iterateSource CTS.next (Track.boundary P w) j=warning P := by
  constructor
  · rintro ⟨j,l,e⟩
    have t : (TrackSignal.atRank P w j).tape=ten := e
    rcases (Track.Timing.pair P w j).mp t with y|y
    · have v := (a.ten g j).mp y
      obtain ⟨k,q⟩ := (a v.terminal).warning g
      have b := v.unique ((a.thirty g k).mp q)
      exact ⟨k,by omega,q⟩
    exact ⟨j,l,y⟩
  rintro ⟨j,l,e⟩
  exact ⟨j,l,(Track.Timing.pair P w j).mpr (.inr e)⟩

theorem exhausts (a : Track.Approaches P w) (g : 0<P.length) :
    window P (Weave.input w) h ↔ ∃n,n≤h+30 ∧ Track.Ends (Track.boundary P w) n := by
  rw [warningAt _ _ _ a g]
  constructor
  · rintro ⟨j,l,e⟩
    exact ⟨_,by omega,(a.thirty g j).mp e⟩
  rintro ⟨n,l,e⟩
  obtain ⟨j,b⟩ := (a e.terminal).warning g
  have y := e.unique ((a.thirty g j).mp b)
  exact ⟨j,by omega,b⟩

theorem exact (a : Track.Approaches P w) (g : 0<P.length) :
    (∃d,window P (Weave.input w) d) ↔ Weave.Stops (Track.machine P).compile (false,w) := by
  constructor
  · rintro ⟨d,e⟩
    obtain ⟨_,_,y⟩ := (exhausts P w d a g).mp e
    exact y.terminal
  intro z
  obtain ⟨j,b⟩ := (a z).warning g
  exact ⟨j,(warningAt P w j a g).mpr ⟨j,Nat.le_refl _,b⟩⟩

theorem monotone (d : Nat) (l : h≤d) : window P w h → window P w d := by
  rintro ⟨j,g,e⟩
  exact ⟨j,by omega,e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
