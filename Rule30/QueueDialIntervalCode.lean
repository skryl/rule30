import Rule30.QueueDialIntervalGate

/-! Finite intervals between a period-137 western plate and a blank eastern tail. Advancing one period toggles the leading label on the whole protected ray. -/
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

theorem shift (a b : Device) (f : a.ref=b.ref) (g : a.index=b.index)
    (h : a.ticks=b.ticks) (s : a.start+1=b.start)
    (i : Int) (l : a.pin≤i) : frame a.seed a.period i=b.seed i := by
  have z := Landing.same a.base a.index a.ticks 0 a.period i l
  have y := Landing.same b.base b.index b.ticks 0 0 i (by unfold Device.pin at l;rw [←h];exact l)
  rw [Ruler.origin,Ruler.origin,Device.base,location] at y
  rw [Device.base,location] at z
  rw [show ∀x t,(Flare.Focus.age x t).x=x.row t from fun _ _ => rfl] at y z
  have e : frame (a.ref.row a.start) a.period=a.ref.row (a.start+1) := by
    rw [Clock.add,Nat.mul_one];rfl
  rw [a.stage,b.stage,Device.line,Device.line,←Landing.board,←Landing.board,Device.base,Device.base]
  rw [z,e,s,f,g,h,←y]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Interval
