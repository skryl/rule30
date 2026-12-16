import Rule30.QueueDialPortalCompiled

/-! On every silent run the exact raw two-counter continuation resumes on the same installed clock. Each future command still has its own unique moving route. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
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
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


namespace Compiled
local notation "core" => ForwardLoom.B67.Parity.raw
local notation "half" => ForwardLoom.B67.Parity.unit
local notation "pay" => Track.Binary.payload
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

def count (h : Nat) (w : Word) :=
  Weave.clock (machine (pay p)).compile (false,(guard p s h w).W) (2+(h+2))

variable {h : Nat} {w : Word}

theorem resume (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) :
    atRank (pay p) (guard p s h w).W (count p s h w)=
      CTS.initial (Track.Binary.source p) (Track.Binary.input p s) := by
  have d := (machine (pay p)).reached (false,(guard p s h w).W) (2+(h+2))
  have f := fork (ForwardLoom.B67.Parity.center p) g z (core p s)
  rw [ForwardLoom.B67.Parity.choose,if_neg (mt (reports p s g z).mpr q),ForwardLoom.B67.Parity.target] at f
  change (machine (pay p)).state (false,(guard p s h w).W) (2+(h+2))=_ at f
  rw [f] at d
  exact d

theorem continued (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) (j : Nat) :
    atRank (pay p) (guard p s h w).W (count p s h w+j)=
      atRank (pay p) (Track.Binary.word p s) j := by
  rw [atRank,Code.plus,←TrackSignal.atRank,resume p s g z q]
  rfl

theorem active (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) (j : Nat) :
    live (program (pay p)) (input (guard p s h w).W) (count p s h w+j) ↔
      live (program (pay p)) (Track.Binary.input p s) j := by
  constructor
  · intro a i l e
    apply a (count p s h w+i) (by omega)
    change (atRank (pay p) (guard p s h w).W (count p s h w+i)).tape=[]
    rw [continued p s g z q]
    exact e
  intro a i l e
  by_cases d : i<count p s h w
  · exact Track.Timing.before_clock (pay p) (false,(guard p s h w).W) (2+(h+2)) d e
  apply a (i-count p s h w) (by omega)
  change (atRank (pay p) (Track.Binary.word p s) (i-count p s h w)).tape=[]
  rw [←continued p s g z q,Nat.add_sub_of_le (by omega : count p s h w≤i)]
  exact e

theorem routeAfter (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) (j t : Nat) :
    let a := guard p s h w
    Route a.U a.board.clock (shape (program (pay p))) (count p s h w+j) t ↔
      live (program (pay p)) (Track.Binary.input p s) j ∧
      t=timing a.U (program (pay p)) (input a.W) (count p s h w+j) := by
  intro a
  have f (b : Test) (k : Nat) : Route b.U b.board.clock (shape (program b.P)) k t ↔
      live (program b.P) (input b.W) k ∧ t=timing b.U (program b.P) (input b.W) k :=
    route _ (p:=program b.P) (w:=input b.W) b.board.loaded rfl _ _
  have y := f a (count p s h w+j)
  have eq : a.P=pay p := rfl
  rw [eq] at y
  rw [←active p s g z q j]
  exact y

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
