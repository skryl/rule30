import Rule30.DoubleRelayBobbinTrackPulseSlotField

/-! No earlier pair in this operation can give an isolated marker,
including if the first generated result was changed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false
set_option maxHeartbeats 1400000

def facts (q : Pair) (o : Option Bool) : Prop :=
  (advance q 40 (coil q o 40)).testBit 2=q.1 ∧
  (coil q o 41).testBit 2=o.getD q.1 ∧
  (coil q o 8).testBit 1=true ∧ (coil q o (left q+8)).testBit 1=true ∧
  (coil q o 47).testBit 1=true ∧ (coil q o (right q+8)).testBit 1=true ∧
  (coil q o 86).testBit 1=(!(o.getD q.1 && q.2))

theorem chart (q : Pair) (o : Option Bool) : facts q o := by
  rcases q with ⟨a,b⟩
  cases o with
  | none =>
    exact (show ∀r s : Bool,facts (r,s) none by unfold facts;decide +kernel) a b
  | some c =>
    exact (show ∀r s z : Bool,facts (r,s) (some z) by unfold facts;decide +kernel) a b c

variable {w : Stock} {x : Row} {n u : Nat} {q : Pair}
variable (g : (plan w).Installed x) (f : Edits) (a : w n=some q)
include g a

theorem delivery :
    let X := trace w x f
    step (X (start n+40)) 3=q.1 ∧
    X (start n+41) 3=(f n).getD q.1 ∧ X (start n+42) 2=(f n).getD q.1 := by
  obtain ⟨i,j,_⟩ := chart q (f n)
  have p := (known g f a 41 (by decide) 2 (by decide)).symm.trans j
  have h : (plan w).Installed (trace w x f 0) := g
  exact ⟨(pin g f a).symm.trans i,p,
    ((follows w x f).pin h (issue a (u:=39) (Or.inr (Or.inr (Or.inl rfl))))).trans p⟩

theorem decision (p : port q u) :
    trace w x f (start n+u+8) 2=(!(decide (u=78) && (f n).getD q.1 && q.2)) := by
  have l := small p
  rw [Nat.add_assoc]
  refine (known g f a (u+8) (by omega) 1 (by omega)).symm.trans ?_
  obtain ⟨_,_,e₁,e₂,e₃,e₄,e₅⟩ := chart q (f n)
  have h : left q ≠ 78 := by unfold left; cases q.1 <;> decide
  have k : right q ≠ 78 := by unfold right; cases q.2 <;> decide
  rcases p with rfl|rfl|rfl|rfl|rfl
  · exact e₁
  · simpa only [decide_eq_false h,Bool.false_and,Bool.not_false] using e₂
  · exact e₃
  · simpa only [decide_eq_false k,Bool.false_and,Bool.not_false] using e₄
  · simpa using e₅

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
