import Rule30.DrumLatchCoordinates

/-! The location of every pin and the effect of a single change at
any of the eligible launch ticks on every later delivery. -/
namespace Rule30.DrumLatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem sum (b : Bool) (r d : Nat) : state b (r+d)=state (state b r) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc,state,ih,state]

theorem block (n : Nat) (b : Bool) (tail : Row) (i : Nat) :
    Block (stage (row n b tail) i)
      (if i%period n=lag n then state b (i/period n) else false) := by
  have u := ((live n b tail).epoch (i/period n)).entry (i%period n)
    (Nat.mod_lt _ (by unfold period;omega))
  rw [← add,Nat.div_add_mod,← location] at u
  exact u

theorem delivery (n : Nat) (b : Bool) (tail : Row) (r : Nat) :
    run (row n b tail) (39*due n r) (site (due n r))=state b r := by
  have z := ((live n b tail).epoch r).arrival
  rw [← add,← location,tapAt] at z
  exact z

theorem emits (n : Nat) (b : Bool) (tail : Row) (r k : Nat) (l : k≤n) :
    run (row n b tail) (39*issue n r k+8) (site (issue n r k))=state b r := by
  have z := ((live n b tail).epoch r).emit l
  rw [← add,← location,lightAt] at z
  exact z

theorem earlier (n r k : Nat) (l : k≤n) : issue n r k<due n r := by
  unfold issue due lag
  omega

theorem changed_delivery (n : Nat) (b : Bool) (tail : Row) (r k d : Nat) (l : k≤n) :
    run (veto (row n b tail) (issue n r k)) (39*due n (r+d)-(39*issue n r k+8))
      (site (due n (r+d)))=(!state b (r+d)) := by
  have z := ((live n b tail).epoch r).trial l
  rw [← add,← location] at z
  cases d with
  | zero =>
    have a := z.1
    rw [afterVeto] at a
    rw [Nat.add_zero]
    refine Eq.trans ?_ a
    unfold issue due lag site
    congr 1 <;> omega
  | succ d =>
    have a := (z.2.epoch d).arrival
    rw [← add,← add,afterVeto] at a
    rw [sum,state,Bool.not_not]
    refine Eq.trans ?_ a
    unfold issue due site
    rw [Nat.mul_add (period n) r (d+1),Nat.mul_succ (period n) d]
    unfold lag period
    congr 1 <;> omega

end Rule30.DrumLatch
