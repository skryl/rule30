import Rule30.CouplerStampMarker

/-! Every header is self-delimiting from the eastern edge.
At qualifying physical dates a single waking column reads a
finite identifier for the entire input. -/
namespace Rule30.Coupler.Stamp
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Seal (leader tail label code tip record)
open Track.Shape (payload_length)

def serial (Q : Word) (j : Nat) := run (yard Q) j (east Q)

variable {Q R : Word}

private theorem shorter (l : Q.length≤R.length)
    (g : ∀j : Nat,↑j≤east Q → serial Q j=serial R j) : Q=R := by
  let z := east R-east Q
  have h (i : Int) (v : 0≤i) : yard Q i=slide (yard R) z i := by
    apply Classical.byContradiction
    intro f
    have m : yard Q≠slide (yard R) z := fun e => f (congrFun e i)
    have e (k : Int) (r : east Q<k) : yard Q k=slide (yard R) z k := by
      rw [slide,Seal.beyond _ _ r,Seal.beyond _ _ (by unfold z;omega)]
    obtain ⟨a,c,b⟩ := exists_rightmost m e
    have y : a≤east Q := Int.le_of_not_gt (fun d => c (e a d))
    have u : i≤a := Int.le_of_not_gt (fun d => f (b i d))
    have w := (Rightmost.after ⟨c,b⟩ (east Q-a).toNat).1
    rw [show a+↑(east Q-a).toNat=east Q by omega,slideRun,slide,
      show east Q+z=east R by unfold z;omega] at w
    exact w (g _ (by omega))
  let k := R.length-Q.length
  have b : z=8*↑k := by unfold z k;rw [endPos,endPos];omega
  have u : Marker (yard R) (8*↑k) := by
    obtain ⟨l,m,r⟩ := seen Q
    rw [h _ (by decide),slide,b,Int.zero_add] at l
    rw [h _ (by decide),slide,b,show (0:Int)+1+8*↑k=8*↑k+1 by omega] at m
    rw [h _ (by decide),slide,b,show (0:Int)+3+8*↑k=8*↑k+3 by omega] at r
    exact ⟨l,m,r⟩
  have p := unique R k (by unfold k;omega) u
  rw [p] at b
  apply Seal.distinguish
  funext i
  by_cases v : 0≤i
  · rw [h _ v,slide,show i+z=i by omega]
  unfold yard
  split
  · rfl
  rw [if_pos (by omega),if_pos (by omega)]

theorem different (g : ∀j : Nat,↑j≤min (east Q) (east R) → serial Q j=serial R j) :
    Q=R := by
  rcases Nat.le_total Q.length R.length with l|l
  · apply shorter l
    intro j p
    exact g _ (by rw [endPos] at p;rw [endPos,endPos];omega)
  symm
  apply shorter l
  intro j p
  exact (g _ (by rw [endPos] at p;rw [endPos,endPos];omega)).symm

end Rule30.Coupler.Stamp
