import Rule30.DoubleRelayBobbinTrackSoloFenceWrite
import Rule30.DoubleRelayBobbinTrackPostReaderOrder

/-! A dedicated stationary listener for an unbounded stream of live commands. The prefix through the installation time is arbitrary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

structure Job where
  source : CTS.Program
  payload : Word
  live : Reader.Live source payload
  east : Row
  period : Nat
  dyadic : ∀j,(period*2^j)%31≠0
  header : ∀i≥(38:Int),Ruler.frame east period i=east i
  start : Nat
  rank : Nat → Nat
  high : ∀n,n≤rank n

def alarm (x : Row) (t : Nat) :=
  run x t 11=false ∧ run x (t+1) 11=false ∧ run x (t+2) 11=false

/-- Protect every earlier cell at the station, and every site east of it
through the same horizon. -/
structure Stage (s : Job) where
  x : Row
  beginAt : Nat
  header : ∀i≥(38:Int),x i=s.east i

def Job.first (s : Job) : Stage s := ⟨s.east,s.start,fun _ _=>rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
