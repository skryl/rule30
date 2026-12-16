import Rule30.DrumPitchCoordinates

/-! Inspect real Rule 30 cells. A single lamp intervention reverses
every subsequent input, even when the stock inverts at every slot. -/
namespace Rule30.DrumPitch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem sum (v b : Bool) (r d : Nat) : state v b (r+d)=state v (state v b r) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc,state,ih,state]

theorem neg (v b : Bool) (r : Nat) : state v (!b) r=(!state v b r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [state,state,ih]
    cases v <;> simp

theorem block (n : Nat) (v b : Bool) (tail : Row) (r i : Nat) (l : i<5*n+4) :
    Block (stage (row n v b tail) (due n r+i)) (if i=0 then state v b r else false) := by
  have u := ((live n v b tail).epoch r).entry i l
  rw [← add,← location] at u
  exact u

theorem restored (n : Nat) (v b : Bool) (tail : Row) (r : Nat) :
    packet (stage (row n v b tail) (due n r)) 0 := by
  rw [location]
  exact ((live n v b tail).epoch r).phaseZero

theorem delivery (n : Nat) (v b : Bool) (tail : Row) (r : Nat) :
    run (row n v b tail) (39*due n r) (site (due n r))=state v b r := by
  have z := ((live n v b tail).epoch r).arrival
  rw [← location,tapAt] at z
  exact z

theorem emits (n : Nat) (v b : Bool) (tail : Row) (r k : Nat) (l : k<n) :
    run (row n v b tail) (39*issue n r k+8) (site (issue n r k))=state v b r := by
  have z := ((live n v b tail).epoch r).emit l
  rw [← add,← location,lightAt] at z
  exact z

theorem earlier (n r k : Nat) (l : k<n) : issue n r k<due n (r+1) := by
  unfold issue due
  rw [Nat.mul_succ]
  unfold period issueAt
  omega

theorem changed_delivery (n : Nat) (v b : Bool) (tail : Row) (r k d : Nat) (l : k<n) :
    run (veto (row n v b tail) (issue n r k)) (39*due n (r+1+d)-(39*issue n r k+8))
      (site (due n (r+1+d)))=(!state v b (r+1+d)) := by
  have z := ((live n v b tail).epoch r).trial l
  rw [← add,← location] at z
  have a := (z.epoch d).arrival
  rw [← add,afterVeto] at a
  rw [sum,state,← neg]
  rw [show (!(xor (state v b r) v))=xor (!state v b r) v by
    cases v <;> simp]
  refine Eq.trans ?_ a
  unfold issue due site
  rw [Nat.mul_add (period n) (r+1) d,Nat.mul_succ (period n) r]
  unfold issueAt period
  congr 1 <;> omega

end Rule30.DrumPitch
