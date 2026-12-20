import Rule30.BlankCodeCandidates

/-!
Two equal eleven-bit words with a blank interval of arbitrary
length between them cannot be the whole output at tick seven.
Each right copy yields an inverse carry. The 24 possible carries
are periodic after at most fourteen blank sites.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

namespace Back

def close (w g : Nat) := scan 7 w 11 (scan 7 0 g (scan 7 w 11 0))

theorem cycle (i : Fin 3) (j : Fin 8) :
    let z := scan 7 (candidate i j) 11 0
    scan 7 0 20 z=scan 7 0 14 z := by
  revert i j
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem excluded (i : Fin 3) (j : Fin 8) (g : Fin 20) : close (candidate i j) g.val ≠ 0 := by
  revert i j g
  decide +kernel

end Back

end Rule30.BlankCode
