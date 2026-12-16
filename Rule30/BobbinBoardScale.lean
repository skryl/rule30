import Rule30.BobbinBoardOffsets

/-! Geometric bounds for installers of increasing sizes. The slope
can be attained in the limit without pushing an independent offset
past the tested command. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open QueueVeto.Compare (Board)
set_option Elab.async false

variable {b d : Board}

theorem uniqueLast {x : Row} {r s : Nat} (a : Last x r) (h : Last x s) : r=s := by
  rcases Nat.lt_trichotomy r s with l|l|l
  · exact Bool.noConfusion (h.1.symm.trans (a.2 _ (by omega)))
  · exact l
  exact Bool.noConfusion (a.1.symm.trans (h.2 _ (by omega)))

theorem increases (z : b.n<d.n) (j : b.index≤d.index) (l : b.width≤d.width) (o : b.k≤d.k) :
    span b<span d := by
  have u : b.unit≤d.unit := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) j)
  have s : b.size≤d.size := Nat.pow_le_pow_right (by decide : 0<2) l
  have a : b.trigger≤d.trigger := by
    rw [triggerDate,triggerDate]
    exact Nat.add_le_add_right (Nat.mul_le_mul u (by omega)) _
  rw [span,span,b.duration.2,d.duration.2]
  omega

theorem smallGap (b : Board) : slack b≤105*b.unit := by
  rw [slack,b.duration.2,Board.unit,Board.scale,QueueVeto.Bobbin.rateEq]
  have g : 62*b.n+17≤b.index := b.room
  have h : b.index<2^b.index := Nat.lt_two_pow_self
  omega

theorem wide (b : Board) : 160*b.size*b.unit≤span b := by
  have h := Nat.mul_le_mul_left b.unit
    (show 4*b.size≤9+4*(b.size+b.k) by omega)
  rw [Nat.mul_comm b.unit (4*b.size),Nat.mul_assoc] at h
  rw [span,triggerDate,Nat.mul_assoc]
  omega

theorem close (p q c : Nat) (h : 4*p<13*q) (l : q+c≤b.width) :
    p*span b+c<q*b.due := by
  have i : b.width<b.size := Nat.lt_two_pow_self
  have u : 0<b.unit := by have := b.enough;omega
  have a := Nat.mul_le_mul_left q (smallGap b)
  have g := Nat.le_mul_of_pos_right (4*c) u
  have s : q*slack b+4*c≤(q*105+4*c)*b.unit := by
    rw [Nat.add_mul,Nat.mul_assoc q]
    exact Nat.add_le_add a g
  have m := Nat.lt_of_le_of_lt s (Nat.mul_lt_mul_of_pos_right
    (show q*105+4*c<160*b.size by omega) u)
  have r := Nat.lt_of_lt_of_le m (wide b)
  have d := Nat.mul_le_mul_right (span b) (show 4*p+1≤13*q by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm 13 q,Nat.mul_assoc q 13,
    gap,Nat.mul_add,Nat.mul_left_comm q 4] at d
  omega

end Rule30.ForwardLoom.Bobbin.BoardBound
