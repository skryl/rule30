import Rule30.QueueDialQuotaOutlet

/-! A physical four-state acceptance bit launches a wave after any chosen multiple of 143 ticks. Site two is checked throughout, independently of the eastern program and tape. -/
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


def station (fs : List Map) (n : Nat) := lengthAt fs+1+143*n
def aligned (fs : List Map) := lengthAt fs%11=0

theorem guard (fs : List Map) (n : Nat) (b : aligned fs)
    (i : Int) (g : i<9+34*↑(143*n:Nat)) :
    mask fs (station fs n) i=Flare.bit (38+i) := by
  have h : Armed (mask fs (station fs n)) fs (station fs n) := fun _ _ => rfl
  rw [west h _ (by unfold station Lead.pin;omega)]
  exact Flare.same (by unfold Lead.pin aligned at *;omega)

def layout (p : CTS.Program) (w : Word) (fs : List Map) (n : Nat) (b : aligned fs) : Seal.Layout where
  p := p
  w := w
  d := edge fs (station fs n)
  n := n
  mask := mask fs (station fs n)
  room := by unfold edge Lead.pin station;omega
  low := guard fs n b

variable (p : CTS.Program) (w : Word) (fs : List Map) (n : Nat) (b : aligned fs)

theorem ready : Armed (layout p w fs n b).stage fs (station fs n) :=
  fun z l => (layout p w fs n b).stageEq z l

private theorem link {x : Row} {k : Nat} (h : Armed x fs k) (a : lengthAt fs+1≤k)
    (g : aligned fs) :
    trace x 2=splice Flare.Mill.Socket.clock (trace (run x (lengthAt fs)) 2) (lengthAt fs) := by
  funext t
  rw [splice,trace]
  split
  · rw [(west h).below t _ (by unfold Lead.pin;omega),Flare.Mill.Socket.clock]
    exact Flare.same (by unfold Lead.pin aligned at *;omega)
  rw [trace,←run_add,Nat.add_sub_of_le (by omega)]

theorem routed :
    let k := station fs n
    let q := layout p w fs n b
    let t := 143*n+lengthAt fs
    run q.board t (Lead.pin k)=flag fs ∧
    (flag fs=true →
      Hit (trace q.board 2) (t+Lead.due k) ∧
      Flare.Cut.PulseAt (run q.board (t+28)) (Lead.anchor k) false) ∧
    (flag fs=false → Quiet (trace q.board 2) ∧
      ∀s z,z<Lead.pin k-9 → run q.board (t+5+s) z=Flare.bit (38+z+39*↑(t+5+s:Nat))) := by
  intro k q t
  have h : Armed q.stage fs k := ready p w fs n b
  have e := result h
  have u : 0<k := by unfold k station;omega
  have z := link fs h (by unfold k station;omega) b
  have y : lengthAt fs=11*(lengthAt fs/11) := by unfold aligned at *;omega
  refine ⟨by unfold t;rw [run_add];exact e.2,?_,?_⟩
  · intro g
    rw [g] at e
    unfold t
    rw [Nat.add_assoc,Nat.add_assoc (143*n) _ 28,run_add]
    refine ⟨q.shiftHit ?_,Lead.send e⟩
    rw [z]
    have v := (Lead.alarm e u).later (fun _ => rfl) (lengthAt fs/11)
    rw [←y] at v
    exact v
  intro g
  rw [g] at e
  refine ⟨q.shiftQuiet ?_,?_⟩
  · rw [z]
    have v := (Lead.quiet e u).later (fun _ => rfl) (lengthAt fs/11)
    rw [←y] at v
    exact v
  intro s z l
  unfold t
  rw [Nat.add_assoc (143*n) _ 5,Nat.add_assoc (143*n) _ s,run_add,
      Nat.add_assoc (lengthAt fs) _ s,run_add _ (lengthAt fs)]
  change run (run q.stage (lengthAt fs)) _ _=_
  rw [Lead.hold e _ _ l]
  exact Flare.same (by unfold Lead.pin aligned at *;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
