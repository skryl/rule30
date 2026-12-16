import Rule30.MovingReelFiniteHeader
import Rule30.ForwardLoomBraidBell110LinkWall

/-! All dyadic ranks are defined on the same physical row, with no truncation. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age)
open Copper.Fuse (count epoch)
open ForwardLoom.Braid.Bell110Dock.East.Link (witness aperiodic)
open Ruler (frame)

set_option maxRecDepth 5000
variable (n k : Nat) (v : Bool)

def floor (j : Nat) : Int :=
  let t : Nat := 128*2^j
  let b := cut (launch (dock n k) k)-2*↑t-100
  b+((↑(witness (t%101))-b)%101)

theorem odd (j : Nat) : (128*2^j)%101≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

theorem fits (j : Nat) :
    floor n k j+2*↑(128*2^j:Nat)≤cut (launch (dock n k) k) := by
  unfold floor;dsimp only;omega

theorem slip (j : Nat) : frame (row n k v) (128*2^j) (floor n k j)≠row n k v (floor n k j) := by
  let t : Nat := 128*2^j
  let i := floor n k j
  let w := witness (t%101)
  have a : i+2*↑t≤cut (launch (dock n k) k) := fits n k j
  have b : frame (row n k v) t i=frame (field101 0) t i := by
    apply light_cone
    intro r _ l
    rw [fixed n k v _ (by omega),field101,Int.zero_add]
  change frame (row n k v) t i≠row n k v i
  rw [b,field101.frame,Int.zero_add,fixed n k v i (by omega)]
  have c : i%101=↑w%101 := by unfold i w t floor;dsimp only;omega
  rw [bit.same (i:=i) c,bit.same (i:=i+11*↑t) (j:=↑w+11*↑(t%101:Nat)) (by omega)]
  exact (aperiodic ⟨t%101,by omega⟩ (odd j)).symm

def gauge : Clock where
  x := row n k v
  d := top n k
  P := 128
  E := age 0 (Bridge.word n v)
  B j := (top n k-floor n k j).toNat
  H := Copper.Flag.topReturn (literal n k v)
  L j := by
    have h := positive n k
    have a := fits n k j
    have z : cut (launch (dock n k) k)≤ -928 := by unfold cut;omega
    rw [show top n k-↑(top n k-floor n k j).toNat=floor n k j by omega]
    exact slip n k v j

theorem table : Queue.Binary.Loaded (gauge n k v) Copper.Flag.program :=
  by
    apply Bridge.fromTop
    simp only [gauge]
    exact literal n k v

theorem address : (gauge n k v).tap (count n+1)=(dock n k).head :=
  by
    apply ((gauge n k v).change _).unique
    simp only [Queue.Fast.Clock.row,gauge,row]
    have a := flip (dock n k) k v
    rw [show (dock n k).r.period=128*2^(count n+1) by rfl] at a
    exact a

end Finite
end Retry
end Rule30.MovingReel
