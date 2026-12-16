import Rule30.QueueDialPortalResume

/-! A one-sided report on every compiled program. The output is complete when the resumed program is known to run forever. -/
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

variable {h : Nat} {w : Word}

theorem sound (g : fits (half p) h w.length) (z : w.length%2=0)
    (d : alarm p s h w) :
    Weave.Stops (machine (pay p)).compile (false,(guard p s h w).W) :=
  (choice p s g z).mpr (Or.inl d)

theorem exact (g : fits (half p) h w.length) (z : w.length%2=0)
    (d : ¬Halts (Two.step p) (Two.stopped p) s) :
    alarm p s h w ↔ Weave.Stops (machine (pay p)).compile (false,(guard p s h w).W) :=
  ((choice p s g z).trans (or_iff_left d)).symm

theorem missed (g : fits (half p) h w.length) (z : w.length%2=0)
    (q : ¬alarm p s h w) :
    Weave.Stops (machine (pay p)).compile (false,(guard p s h w).W) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (choice p s g z).trans (or_iff_right q)

theorem liveSignal (g : fits (half p) h w.length) (z : w.length%2=0) :
    let a := guard p s h w
    Route a.U a.board.clock (shape (program a.P)) a.k a.launch ∧
      a.launch<a.board.lag ∧ a.board.lag<timing a.U (program a.P) (input a.W) (a.k+1) ∧
      (∀q,a.pulseAt q=a.voltage) ∧ (a.voltage=true ↔ alarm p s h w) := by
  intro a
  have y : a.Valid := valid p s g z
  have v : a.voltage=vote w := a.value y
  exact ⟨a.launched y,(a.span y).1,(a.span y).2,a.sameTap y,by rw [v,reports p s g z]⟩

theorem dimensions (h : Nat) (a b : Word) (e : a.length=b.length) :
    let x := guard p s h a
    let y := guard p s h b
    x.W.length=y.W.length ∧ x.k=y.k ∧ x.U=y.U := by
  intro x y
  have t (P v : Word) (m j : Nat) :
      (test P m h j a v 0).W.length=(test P m h j b v 0).W.length := by
    simp only [test,gated,load,List.length_append,ForwardLoom.B67.Parity.pair_length,dimensionFirst,e]
  have d : x.W.length=y.W.length := t (pay p) (core p s) (half p) (half p)
  have r : x.k=y.k := by
    change rank (pay p) (half p) h (half p) a.length (core p s) (slot p s)=
      rank (pay p) (half p) h (half p) b.length (core p s) (slot p s)
    rw [e]
  have f : x.P=y.P := rfl
  have t : x.x.length=y.x.length := e
  refine ⟨d,r,?_⟩
  rw [Test.U,Test.U,Test.cap,Test.cap,Weave.length,Weave.length,d,r,f,t]

end Compiled

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
