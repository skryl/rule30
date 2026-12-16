import Rule30.QueueDialCantorCross

/-! The live warning is beyond the entire input. The same clock holds an off-path low-head parse with the identical tail earlier. Its first differing cell is the veto site in moving coordinates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 1800
set_option maxHeartbeats 80000


def muted : Word := false::List.replicate 9 false
variable (P w : Word) (h j : Nat)
local notation "input" => Weave.input

def twinDate := slot j (lane P w h j)+pace P w h*(waitAt h j+age j muted)
def twinRow := frame (row P w h) (twinDate P w h j)
def mainClock := runner P w h j (lane P w h j)

theorem generated (e : Warn P w j) : (input w).length≤j := by
  rw [Weave.length]
  apply Nat.le_of_not_gt
  intro a
  unfold Warn Track.boundary at e
  apply Track.Timing.first_low_mod (Track.machine P).compile (false,w) j a
  · rw [e];rfl
  rw [e];rfl

theorem startBound (e : Warn P w j) : age 0 (input w)≤age j muted := by
  have g := Nat.pow_le_pow_right (by decide : 0<2) (generated P w j e)
  have b := (Binary.bounds (input w)).2
  rw [Nat.pow_succ] at b
  have := Nat.two_pow_pos j
  rw [age,age,show Binary.body muted=1023 by decide]
  omega

private theorem clockTime (b : Nat) (q : Seal.Layout) (v : Word) (t r s : Nat)
    (a : age 0 v≤s) :
    (reader b q v t r).row (s-age 0 v)=frame q.board (t+speed b q*(r+s)) := by
  change frame (frame q.board (beginAt b q v t r)) (speed b q*(s-age 0 v))=_
  rw [←Ruler.add,beginAt,Nat.add_assoc t,←Nat.mul_add,Nat.add_assoc r,Nat.add_sub_of_le a]

private theorem earlierRow (e : Warn P w j) :
    let s := age j muted
    let b := age 0 (input w)
    (mainClock P (input w) h j).row (s-b)=twinRow P (input w) h j := by
  intro s b
  let x := input w
  let t := slot j (lane P x h j)
  let r := waitAt h j
  have a : b≤s := startBound P w j e
  rw [twinRow,installed]
  exact clockTime (boost P x h) (layout P x h) x t r s a

theorem separation (l : j≤h) :
    twinDate P w h j+2*stride P w h j=moment P w h j := by
  have g : age j muted+2*2^j=epoch j := by
    rw [age,show Binary.body muted=1023 by decide,epoch];omega
  rw [twinDate,stride,Nat.mul_left_comm 2,Nat.add_assoc,←Nat.mul_add,Nat.add_assoc (waitAt h j),
    g,offset h j l,←factor,moment,Nat.add_comm]

theorem alternative (l : j≤h) (e : Warn P w j) (a : live (program P) (input w) j) :
    let x := input w
    parse (mainClock P x h j) (raw (program P)).length (twinRow P x h j) j muted=true ∧
    (∀d,Move (mainClock P x h j) (shape (program P)) (twinRow P x h j) d ↔ d=2^j*3) ∧
    Rightmost (frame (row P x h) (moment P x h j)) (twinRow P x h j) (address P x h j) := by
  intro x
  obtain ⟨_,y,z⟩ := Binary.reaches (c:=mainClock P x h j) rfl a
  change _=age j (tapeAt (program P) (input w) j) at y
  change (tapeAt (program P) (input w) j).length≤_ at z
  rw [(output P w j e).1] at y z
  have q : (mainClock P x h j).E+(age j muted-age 0 x)=age j muted :=
    Nat.add_sub_of_le (startBound P w j e)
  have r := earlierRow P w h j e
  refine ⟨?_,?_,?_⟩
  · rw [←r]
    exact (Binary.parsed _ q z ..).mpr ⟨rfl,rfl⟩
  · intro d
    have f : Binary.Loaded (mainClock P x h j) (program P) := ready P x h j _ l (small P x h j)
    rw [←r,Binary.rawMove _ f q z]
    simp [muted,Binary.cost,Binary.pop,Binary.emit,production,Binary.body]
  have c := Binary.contrast _ y q
  have v : (mainClock P x h j).row (elapsed (program P) x j)=frame (row P x h) (moment P x h j) := by
    rw [mainClock,view P x h j _ j a,(writes P w h j _ l e).1];rfl
  have b : (mainClock P x h j).tap (j+1)=address P x h j := rank P x h j _
  rw [r,v,b] at c
  exact c

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cantor
