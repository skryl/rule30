import Rule30.CompassQueueFlareRetryAblate

/-! Compare complete ordinary histories against six histories
with one designated cell edited at its active launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet

def edit (x : Row) (d : Nat) (j : Int) (t : Nat) :=
  if t<d then run x t else run (Copy.flip (run x d) j) (t-d)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem cut : scan false false 3465 0 (seed (fuel true false ^^^ 2^32))=true := by
  decide +kernel

theorem removeFirst (b : Bool) (t : Nat) :
    alarm.fires (edit (start true b) 0 74 t) ↔ b=true ∧ t=2936 := by
  rw [edit,if_neg (by omega),run,Nat.sub_zero]
  cases b
  · have h : Copy.flip (start true false) 74=put (fuel true false ^^^ 2^32) :=
      switch _ 32
    rw [h,checked (a:=false) (b:=false) (normal _) (beginTop _) cut]
    simp
  rw [retry,exact]
  simp

variable (a : Bool) (t : Nat)

theorem removeWriter :
    alarm.fires (edit (start a true) (writer a) ↑(writerSite a) t) ↔ a=true ∧ t=221 := by
  have u : writer a≤6 := by cases a <;> decide
  rw [edit]
  split
  · rw [exact];simp [show t≠2936 by omega]
  rename_i l
  change alarm.fires (run (edited a (writer a) (writerSite a)) _) ↔ _
  rw [writerEdit,Nat.add_sub_of_le (by omega)]

theorem removeChild :
    alarm.fires (edit (start a true) (child a) 846 t) ↔ a=true ∧ t=221 := by
  have u : 786≤child a ∧ child a≤790 := by cases a <;> decide
  rw [edit]
  split
  · rw [exact];simp [show t≠2936 by omega]
  exact iff_of_false (childEdit a _) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
