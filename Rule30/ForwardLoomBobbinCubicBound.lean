import Rule30.ForwardLoomBobbinCubicCost

/-! Grouping the active runs suffices for a uniform cubic bound. The number of delivered pulses contributes only an additive cost. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

theorem scale {x y : Nat} (h : 2*x≤y) : 8*x^3≤y^3 := by
  have w := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow] at w
  exact w

theorem budget (k : Nat) : total (clock k)+30≤35*(k+1)^3 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [clock];decide +kernel
    | 1 => rw [clock];decide +kernel
    | j+2 =>
      have a := ih (j/2) (by omega)
      have b := ih (j-j/2) (by omega)
      have x := scale (x:=j/2+1) (y:=j+2+1) (by omega)
      have y := scale (x:=j-j/2+1) (y:=j+2+1) (by omega)
      have h := double (clock (j/2)) (clock (j-j/2))
      rw [clock]
      omega

theorem cubic (n i : Nat) : (release n i).length≤35*n^3+i := by
  cases n with
  | zero => simp [release,pulse]
  | succ k =>
    have h := budget k
    have a := length_le (clock k).left
    have b := length_le (clock k).right
    rw [total] at h
    simp only [release,load,middle,zeros,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
