import Rule30.QueueVetoFuseTrackStamp

/-! The start of the generated region and the first twelve
generated commands have exact lengths for every compiled table. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Stamp
open Track (machine)
open Queue.Flare.Focus.Path (live)

def packet (b : Bool) := Weave.record (some b)++Weave.record none
def output (P w : Word) := Weave.middle (Weave.stream (machine P).compile (false,w))
def edge (w : Word) := 8*w.length

variable (P : Word) (b : Bool) (w : Word)

theorem fold : output P (b::w)=packet b++output P w := by
  rw [output,output,Weave.stream,Weave.stream]
  dsimp only
  rw [List.flatMap_cons,Weave.middle,List.flatMap_append]
  cases b <;> rfl

theorem width : (output P w).length=12*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [fold,List.length_append,ih,show (packet b).length=12 by cases b <;> rfl,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem cost : Weave.cost (machine P).compile (false,w)=20*w.length := by
  change 8*w.length+(output P w).length=_
  rw [width];omega

theorem length : (atRank P w (edge w)).tape.length=12*w.length := by
  change (iterateSource CTS.next (Weave.start (machine P).compile (false,w))
    (8*(false,w).2.length)).tape.length=_
  rw [Weave.middleAt]
  exact width P w

theorem low : ∃u,(atRank P (b::w) (edge (b::w))).tape=false::u := by
  change ∃u,(iterateSource CTS.next (Weave.start (machine P).compile (false,b::w))
    (8*(false,b::w).2.length)).tape=false::u
  rw [Weave.middleAt]
  change ∃u,output P (b::w)=false::u
  rw [fold]
  cases b <;> exact ⟨_,rfl⟩

theorem twelve :
    (atRank P (b::w) (edge (b::w)+12)).tape.length=12*w.length+8 := by
  change (iterateSource CTS.next (Weave.start (machine P).compile (false,b::w))
    (8*(false,b::w).2.length+12)).tape.length=_
  rw [Code.plus,Weave.middleAt]
  change (iterateSource CTS.next (⟨Weave.slot false,output P (b::w)⟩ :
    CTS.Config (table P)) 12).tape.length=_
  have v := Code.passBy (p:=table P) (Weave.slot false) (packet b) (output P w)
  rw [show (packet b).length=12 by cases b <;> rfl] at v
  rw [fold,v]
  dsimp only
  rw [List.length_append,width]
  cases b <;> rfl

theorem allowed : Genuine P (b::w) (edge (b::w)+12) := by
  intro i l
  exact Track.Timing.before_sweep P (false,b::w) (t:=i) (by
    rw [cost,List.length_cons]
    unfold edge at l;rw [List.length_cons] at l;omega)

end Stamp
end Rule30.QueueVeto.FuseTrack
