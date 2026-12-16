import Rule30.PentaPulseCone

/-! A stationary or uniformly subluminal detector cannot intercept
the direct report indefinitely. A signal freshly sent from the tap
faces a growing minimum delivery delay. -/
namespace Rule30.Penta.Pulse
set_option Elab.async false
open Observer (row)
variable {j t k : Nat} {x : Int}

theorem Place.less (h : Place x t j) (pos : 0<k) (a : k≤margin j) :
    (k:Int)*(↑t-x+↑(margin j)) < ↑t := by
  unfold Place at h
  by_cases e : 0≤(t:Int)-x+↑(margin j)
  · exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (by omega) e) h
  have u : (k:Int)*(↑t-x+↑(margin j)) < (k:Int)*0 :=
    Int.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

theorem Place.beyond (h : Place x t j) (pos : 0<k) (a : k≤margin j) {y : Int} (b : y≤margin j)
    {v : Int} (e : (k:Int)*v ≤ (k:Int)*↑t-↑t) : y+v < x := by
  have f := h.less pos a
  rw [Int.mul_add,Int.mul_sub] at f
  have u : (k:Int)*y ≤ (k:Int)*↑(margin j) :=
    Int.mul_le_mul_of_nonneg_left b (by omega)
  apply Int.lt_of_not_ge
  intro z
  have r := Int.mul_le_mul_of_nonneg_left z (show 0≤(k:Int) by omega)
  rw [Int.mul_add] at r
  omega

theorem escaped (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State) {b : Int}
    (l : b ≤ j) : b < site c a s j := by
  have g := margin_bound j
  have t := (speed c a s j).beyond (k:=1) (by decide) (by omega) (y:=b) (by omega)
    (v:=0) (by simp)
  omega

theorem behind (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State)
    (path : Nat → Int) (b : Int) (slow : ∀u, (k:Int)*(path u-b) ≤ (k:Int)*↑u-↑u)
    (pos : 0<k) (start : k≤j) (offset : b≤j) :
    path (time c a s j) < site c a s j := by
  have g := margin_bound j
  have t := (speed c a s j).beyond (k:=k) pos (by omega) (y:=b) (by omega)
    (slow (time c a s j))
  omega

theorem Place.delay (h : Place x t j) (pos : 0<k) (a : k≤margin j) {r : Nat} {z : Int}
    (b : z+↑r≤margin j) {d : Nat} (e : (k:Int)*↑d ≤ (k:Int)*↑t-↑t)
    {u v : Row} (same : ∀i, i<x-↑r → u i=v i) :
    run u d z = run v d z := by
  have f := h.beyond pos a b e
  exact light_cone fun i _ hi => same i (by omega)

theorem diagnostic (c : CTS.Program) (a : Two.CM.Table) (s : Two.CM.State)
    {r d : Nat} {z : Int} (pos : 0<k) (start : k≤j) (offset : z+↑r≤j)
    (early : k*d + time c a s j ≤ k*time c a s j)
    (v : Row) (same : ∀i, i<site c a s j-↑r →
      run (row c (input a s)) (time c a s j) i=v i) :
    run (row c (input a s)) (time c a s j+d) z = run v d z := by
  have g := margin_bound j
  rw [run_add]
  apply (speed c a s j).delay (k:=k) (r:=r) pos (by omega) (by omega) _ same
  rw [←Int.natCast_mul,←Int.natCast_mul]
  omega

end Rule30.Penta.Pulse
