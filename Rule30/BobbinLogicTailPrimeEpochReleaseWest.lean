import Rule30.BobbinLogicTailPrimeEpochReleaseLayout
import Rule30.TransitWestProgram
import Rule30.Nand

/-!
Launch the Boolean release into an arbitrary prescribed western
receiver at one fixed date. Exactly one bit at its eastern edge
depends on the formula. The complete half-line behind it is common
to both values. Coordinates are now those of the left-moving frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace West
set_option maxHeartbeats 500000
open Rule30.Carrier (ray Agree)
open Rule30.Transit.West (shift shift_ray)

variable {α : Type}

def count (r : Formula α) := offset (Initial.program [] r)
def start (r : Formula α) := 48*count r+424
def delta (r : Formula α) : Int := 2*↑(start r)-↑(boundary [] r)-8

def prepulse (i : Nat) := cold :: (Twin.train body [] (i+8) ++ prep)
def slice (z : Row) : Tape := fun j => z (8-↑j)
def load (r : Formula α) (z : Row) := Repeat.unscan (prepulse (count r)) (slice z)
def row (r : Formula α) (z : Row) (v : α → Bool) :=
  shift (board v [] r (load r z)) (delta r)
def marked (z : Row) (b : Bool) : Row := fun j => if j=8 then z j ^^ b else z j

theorem firstMarker {x s : Tape} {n i : Nat} {b : Bool}
    (h : watch x n i b) (d : drop x n=Repeat.unscan Switch.two s) :
    drop (steps x (Release.date i+1)) n=
      fill (if b then warm else cold) (contact i s) := by
  obtain ⟨p,g⟩ := enter h d
  have t : ∃u,gap b=(if b then warm else cold)::u := by
    cases b <;> exact ⟨_,rfl⟩
  obtain ⟨u,e⟩ := t
  have f : Future (steps x (Release.date i)) n [if b then warm else cold] := by
    rw [e,future_cons] at p
    rw [future_cons]
    exact ⟨p.1,rfl⟩
  rw [Future,List.length_singleton] at f
  rw [steps_add,Repeat.before,g]
  change fillTrace (trace (steps (steps x (Release.date i)) 1) n 1) _=_
  rw [f];rfl

theorem insert (r : Formula α) (z : Row) (b : Bool) :
    fill (if b then warm else cold) (contact (count r) (load r z))=slice (marked z b) := by
  have e : fill cold (contact (count r) (load r z))=slice z := by
    have h := Repeat.packed (prepulse (count r)) (slice z)
    rw [prepulse,fillTrace,fill_append] at h
    exact h
  generalize contact (count r) (load r z)=q at e ⊢
  funext j
  have h := congrFun e j
  cases j with
  | zero =>
    rw [slice,marked,if_pos (show (8:Int)-↑(0:Nat)=8 by omega)]
    rw [fill,slice] at h
    rw [fill,←h]
    generalize q 0=y
    cases b <;> cases y <;> rfl
  | succ j =>
    rw [slice,marked,if_neg (show (8:Int)-↑(j+1:Nat)≠8 by omega)]
    cases j <;> cases b <;> exact h

theorem ready (r : Formula α) (z : Row) (v : α → Bool) :
    drop (steps (initial v [] r (load r z)) (start r)) (boundary [] r)=
      slice (marked z (r.eval v)) := by
  obtain ⟨h,d⟩ := launch v [] r (load r z)
  have e := firstMarker h d
  rw [show index v [] r=count r by simp [index,count,Tally.total],
    show Release.date (count r)+1=2+start r by unfold start Release.date;omega,
    steps_add,insert] at e
  exact e

theorem reach (r : Formula α) (z : Row) (v : α → Bool) :
    Agree 8 (Carrier.ray (row r z v) (start r)) (marked z (r.eval v)) := by
  intro j l
  let k := (8-j).toNat
  have e := congrFun (ready r z v) k
  rw [drop,slice,show 8-(k:Int)=j by unfold k;omega] at e
  rw [row,shift_ray,Rule30.Transit.West.shift,Carrier.ray,board,
    show j+delta r-↑(start r)=↑(start r)-↑(boundary [] r+k:Nat) by unfold delta k;omega,
    SixPulse.sample]
  exact e

end West

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
