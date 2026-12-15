import Rule30.CompassBellCrestSelectorGateData

namespace Rule30.HiddenTile.Difference.Gate
open Pace (seam body Piece)

def flip (x : Row) : Row := fun i => if i= -9 then !(x i) else x i

def revised (s : Bool) : Nat → Nat → Nat → Bool
  | 0,k,v => probe (!s) 32 0 (50+k,2^50*v+pad false true)
  | f+1,k,v => probe (!s) 32 0 (50+k,2^50*v+pad false true) ||
      (revised s f (k+1) (v%2^k) && revised s f (k+1) (2^k+v%2^k))

theorem moved : revised true 0 78 (body Piece.middle 0 ^^^ 32)=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem restored : ∀i : Fin seam.count,
    revised false 3 (seam.width i.val) (seam.value i.val ^^^ 32)=true :=
  by decide +kernel

end Rule30.HiddenTile.Difference.Gate
