import Rule30.QueueDialFactorEcho

/-! A literal tape and table persist to the east of every trial. The exteriors are fixed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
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


open Flare (same)
def stop (a : Device) := (↑a.rail.length+1:Int)-a.shift

def code (f : Word → Device) : Encoding where
  left := ⟨List.ofFn fun i : Fin 143 => Flare.bit (46-↑i.val),
    by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start _ := -58
  data w := TrackSignal.Span.patch (-58) (stop (f w)) (f w).seed

theorem top (a : Device) (i : Int) (l : stop a<i) : a.seed i=false := by
  have g : (↑a.rail.length+1:Int)<i+a.shift := by unfold stop at l;omega
  have z := a.address
  have v : 1≤(↑a.rail.length+1:Int) := by omega
  rw [a.first _ (by unfold Device.d at z;omega)]
  rw [Clock.fixed _ _ _ (by change (1:Int)≤_;omega)]
  exact HeadSplit.above a.rail.length (Watched.pack a.rail) _ g

theorem encoded (f : Word → Device) (w : Word) :
    (code f).row w=(f w).seed := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i e
    rw [(f w).exterior _ e]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [TrackSignal.Span.patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (-58:Int)+↑(i-(-58)).toNat=i by omega]
  rename_i e
  simp only [TrackSignal.Span.patch,List.length_ofFn] at e
  rw [top _ _ (by omega)]
  simp [Watched.code,Period.read]


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
