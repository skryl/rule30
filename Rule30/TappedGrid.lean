import Rule30.TappedGridCore
namespace Rule30.Ruler.Tapped.Flow.Demo
open Six.Route.Wide

theorem grid_at (i : Nat) (le : i≤64) : Band (frame seed (49152*i)) (grid i) := by
  induction i with
  | zero =>
    rw [show grid 0=reference 0 by decide]
    exact actual 0 (by decide)
  | succ i ih =>
    have h : i<64 := by omega
    rw [Nat.mul_succ,add]
    have z := standard (n:=4096) (f:=grid) (g:=fun j => grid (j+1)) h (ih (by omega)) verified
    rw [show 12*4096=49152 by decide] at z
    exact z

theorem shift_at (i : Nat) (lt : i<64) : Band (phase (128*i+71)) (shift i) := by
  rw [phase,show 384*(128*i+71)=49152*i+12*2272 by omega,add]
  exact standard (n:=2272) (f:=grid) (g:=shift) lt (grid_at i (by omega)) offset_shift

end Rule30.Ruler.Tapped.Flow.Demo
