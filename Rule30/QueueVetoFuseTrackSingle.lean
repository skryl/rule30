import Rule30.QueueVetoFuseTrackTrial

/-! A generated comparison for the actual eight-phase compiler.
A one-letter input is consumed in the first eight commands.
The two new tapes differ in the position of their sole high. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false

open Track.Timing (ten)

def single (P : Word) (b : Bool) : Trial :=
  ⟨P,[b],10,if b then 2103801 else 2101755⟩

def remaining (b : Bool) : Word :=
  if b then false::true::List.replicate 8 false else ten

variable (P : Word) (b : Bool)

theorem generated : (single P b).tape=remaining b := by
  change (iterateSource CTS.next (Weave.start (Track.machine P).compile (false,[b])) 10).tape=_
  have d := Weave.middleAt (Track.machine P).compile (false,[b])
  rw [show 8*(false,[b]).2.length=8 from rfl] at d
  rw [show (10:Nat)=8+2 from rfl,Code.plus,d]
  cases b <;> rfl

theorem genuine : (single P b).Genuine := by
  rw [Trial.certified]
  constructor
  · intro i l
    change i<10 at l
    exact Track.Timing.before_sweep P (false,[b]) (t:=i) (by
      cases b <;> change i<20 <;> omega)
  rw [Queue.Binary.elapsed]
  change (single P b).u=age 10 (single P b).tape-age 0 (Weave.input [b])
  rw [generated]
  cases b <;> rfl

theorem width : (single P b).tape.length=10 := by rw [generated];cases b <;> rfl

theorem reading : run (single P b).seed (single P b).ticks (single P b).site=(!b) := by
  let a := single P b
  rw [a.contact _ (a.state (genuine P b)),generated]
  cases b <;> rfl

theorem choice : (single P b).Heard ↔ b=false := by
  rw [(single P b).signal (Nat.le_refl _) (genuine P b),generated]
  cases b <;> decide

theorem active :
    FuseLine.First (single P false).seed 0 (date (single P false).ticks) ∧
    FuseLine.live (run (single P false).seed (date (single P false).ticks)) 0 :=
  (single P false).arrival (Nat.le_refl _) (genuine P false) (by rw [generated];rfl)

theorem idle : ¬(single P true).Heard :=
  (single P true).quiet (Nat.le_refl _) (genuine P true) (by rw [generated];rfl)

end Rule30.QueueVeto.FuseTrack
