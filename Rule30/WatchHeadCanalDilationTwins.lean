import Rule30.WatchHeadCanalDilationDynamics

/-! Compare any two mode assignments, one on the positive grid
and the other on a high decoy. The entire lower half-line through
the first decisive register differs in one literal cell. -/
namespace Rule30.SparseTag.Square.Dilation
set_option maxRecDepth 4500

variable (n : Nat) (xs ys : Bits) (e : xs.length=ys.length)
include e

theorem constantBoard (w : Bits) (k : Nat) :
    board n xs w k=board n ys w k := by rw [sameBoard,sameBoard,e]

theorem constantEdit (w : Bits) (k : Nat) (j : Bool) :
    edited n xs w k j=edited n ys w k j := by rw [sameEdit,sameEdit,e]

variable (i : Nat) (z : Bool) (h : i<n) (v : valueAt n xs.length (defect n i z)=true)
include h v

theorem prior (k : Nat) (l : k<i+1) :
    let m := cell n xs.length k
    let x := board n xs (intact n) k
    let y := board n ys (defect n i z) k
    x m=true ∧ y m=true ∧
    ∀j,m-18≤j → j≤m → x j=y j := by
  rw [←constantBoard n xs ys e,sameBoard,sameBoard,sameSite]
  exact Bars.prior n _ i z h v k l

theorem single :
    let k := i+1
    let x := board n xs (intact n) k
    let y := edited n ys (defect n i z) k false
    ∀j≤cell n xs.length k,y j=x j := by
  dsimp only
  rw [←constantEdit n xs ys e,sameBoard,sameEdit,sameSite]
  exact Bars.single n _ i z h v

end Rule30.SparseTag.Square.Dilation
