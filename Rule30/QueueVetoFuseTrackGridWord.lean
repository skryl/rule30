import Rule30.QueueVetoFuseTrackGrid

/-! Both runs have a generated high twenty commands before
the trial. At the trial, one has the true second warning while
the other has a generated low and will never empty. -/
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
namespace Grid
open Track (machine thin)
open Track.Timing (ten sticky)
open Queue.Flare.Focus.Path (live)

def count (b : Bool) := if b then 8830588028939 else 2053
def priorCount (b : Bool) := if b then 36170636174827525 else 2053
def width (b : Bool) := if b then 42 else 10
def priorWidth (b : Bool) := if b then 54 else 10

set_option maxHeartbeats 2000000 in
theorem short : ∀ b : Bool,
    let u := (atRank P (block b) 170).tape
    let v := (atRank P (block b) 190).tape
    u.length=priorWidth b ∧ u.head?=some true ∧ 2*body u+5=priorCount b ∧
    v.length=width b ∧ v.head?=some (!b) ∧ 2*body v+5=count b := by
  decide +kernel

variable {w : Word} {m : Nat} {b : Bool}

theorem first (g : Good m b w) :
    let u := (atRank P w (rank w-20)).tape
    u.length=priorWidth b ∧ u.head?=some true ∧ 2*body u+5=priorCount b := by
  rw [←below g,show base w+190-20=base w+170 by omega,lower g]
  exact ⟨(short b).1,(short b).2.1,(short b).2.2.1⟩

theorem second (g : Good m b w) :
    let v := (atRank P w (rank w)).tape
    v.length=width b ∧ v.head?=some (!b) ∧ 2*body v+5=count b := by
  rw [←below g,lower g]
  exact (short b).2.2.2

theorem persists (g : Good m b w) :
    live (table P) (Weave.input w) (rank w+1) := by
  intro i l h
  have e : (atRank P w i).tape=[] := h
  have u := sticky e (rank w-i)
  rw [atRank,←Code.plus,Nat.add_sub_of_le (show i≤rank w by omega)] at u
  have q := (second g).2.1
  rw [atRank,u] at q;contradiction

theorem warning (g : Good m false w) :
    (atRank P w (rank w-20)).tape=ten ∧ (atRank P w (rank w)).tape=ten :=
  ⟨(Beacon.unique ..).mp ⟨(first g).1,(first g).2.1⟩,
   (Beacon.unique ..).mp ⟨(second g).1,(second g).2.1⟩⟩

end Grid
end Rule30.QueueVeto.FuseTrack
