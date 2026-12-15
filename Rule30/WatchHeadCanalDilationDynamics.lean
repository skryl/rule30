import Rule30.WatchHeadCanalDilationVeto

/-! The common second stage visits every literal pair. In a
high decoy its first register drop has the same index even if
the mode bits change all previous physical dates. -/
namespace Rule30.SparseTag.Square.Dilation
open Cable.Duplex (act)
open Pivot (domain)
set_option maxRecDepth 4500

def register (n : Nat) (xs w : Bits) (k : Nat) := board n xs w k (cell n xs.length k)
def pair (n b : Nat) (w : Bits) (k : Nat) := Bars.pair n (base b) w k

variable (n : Nat) (xs w : Bits) (k : Nat)

theorem aligned : register n xs w k=Bars.register n (base xs.length) w k := by
  rw [register,sameBoard,sameSite];rfl

theorem startValue (p : domain n w) : register n xs w 0=valueAt n xs.length w := by
  rw [aligned];exact Bars.startValue n _ w p

theorem move (p : domain n w) (l : k<count n xs.length) :
    let y := board n xs w k
    let m := cell n xs.length k
    Cable.Duplex.read y m=pair n xs.length w k ∧
    run y 9 (m-7)=register n xs w (k+1) ∧
    register n xs w (k+1)=act (pair n xs.length w k) (register n xs w k) := by
  rw [sameBoard,sameSite,aligned,aligned]
  exact Bars.move n _ w k p l

theorem intactRun (l : k≤count n xs.length) : register n xs (intact n) k=true := by
  rw [aligned];exact Bars.intactRun n _ _ l

theorem firstDrop (i : Nat) (z : Bool) (h : i<n)
    (v : valueAt n xs.length (defect n i z)=true) (l : k≤count n xs.length) :
    register n xs (defect n i z) k=true ↔ k≤i+1 := by
  rw [aligned];exact Bars.firstDrop n _ _ i z h v l

theorem controlRun (l : k<count n xs.length) :
    let y := board n xs (control n xs.length) k
    let m := cell n xs.length k
    let p := Cable.Duplex.read y m
    p.1=p.2 ∧ y m=false ∧ run y 9 (m-7)=false := by
  rw [sameBoard,sameSite]
  exact Bars.controlRun n _ k l

end Rule30.SparseTag.Square.Dilation
