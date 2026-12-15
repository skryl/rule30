import Rule30.HiddenTileWillowPlace

/-! Two consecutive generated children can each be necessary.
After the pushes a list of arbitrarily many further positive
jobs can retain both slots, still sensitive to every child tap. -/
namespace Rule30.HiddenTile.Willow

def both (i : Slot) := older i && newer i
def keep : Job where
  before i := i
  after s := [1,1,2,3,0][s.val]!
  datum := true
def waitFor (n : Nat) (a b : Bool) := push a::push b::List.replicate n keep

theorem keep.pass (i : Slot) : keep.pass i=i := by decide +revert
theorem keep.miss (i : Slot) :
    keep.apply false i=pair (!older i) (newer i) := by decide +revert

theorem waitFor.same (n : Nat) (i : Slot) : eval (List.replicate n keep) i=i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,eval,keep.pass,ih]

theorem waitFor.value (n : Nat) (a b : Bool) (i : Slot) :
    eval (waitFor n a b) i=pair a b := by
  rw [waitFor,eval,eval,waitFor.same,push.pass,push.pass,pair.right]

theorem waitFor.report (n : Nat) (a b : Bool) (i : Slot) :
    Recorded (run (board (waitFor n a b) i both)) (n+2) (a && b) := by
  have h := measured (waitFor n a b) i both
  rw [waitFor.value,both,pair.left,pair.right] at h
  simpa [waitFor] using h

theorem waitFor.first (n : Nat) (a b : Bool) (i : Slot) :
    Recorded (veto (board (waitFor n a b) i both) (n+2) 0) (n+2) ((!a) && b) := by
  have h := intervention [] (push a) (push b::List.replicate n keep) i both
  rw [modified,eval,eval,waitFor.same,push.apply,push.pass,pair.right,both,pair.left,pair.right] at h
  simpa [waitFor,push] using h

theorem waitFor.second (n : Nat) (a b : Bool) (i : Slot) :
    Recorded (veto (board (waitFor n a b) i both) (n+2) 1) (n+2) (a && (!b)) := by
  have h := intervention [push a] (push b) (List.replicate n keep) i both
  rw [modified,waitFor.same,eval,eval,push.apply,push.pass,pair.right,both,pair.left,pair.right] at h
  simpa [waitFor,push] using h

theorem waitFor.later (k m : Nat) (a b : Bool) (i : Slot) :
    Recorded (veto (board (waitFor (k+(m+1)) a b) i both) (k+(m+1)+2) (k+2))
      (k+(m+1)+2) ((!a) && b) := by
  have h := intervention (waitFor k a b) keep (List.replicate m keep) i both
  rw [modified,waitFor.same,waitFor.value,show (!keep.datum)=false by rfl,
    keep.miss,pair.left,pair.right,both,pair.left,pair.right] at h
  rw [waitFor,←List.replicate_append_replicate,List.replicate_succ]
  simpa [waitFor,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem waitFor.necessary (n k : Nat) (i : Slot) (l : k<n+2) :
    Recorded (veto (board (waitFor n true true) i both) (n+2) k) (n+2) false := by
  match k with
  | 0 => exact waitFor.first n true true i
  | 1 => exact waitFor.second n true true i
  | k+2 =>
    obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le (show k+1≤n by omega)
    rw [show n=k+(m+1) by omega]
    exact waitFor.later k m true true i

theorem waitFor.generated (n : Nat) (a b : Bool) (i : Slot) :
    let x := board (waitFor n a b) i both
    let first := occupied (launch x (n+2) 0)
    let second := occupied (launch x (n+2) 1)
    (first ↔ a=true) ∧ (second ↔ b=true) ∧
      (Elm.alarm (run x) ↔ first ∧ second) := by
  have u : occupied (launch (board (waitFor n a b) i both) (n+2) 0) ↔ a=true := by
    simpa only [List.nil_append,List.length_cons,List.length_replicate,List.length_nil,waitFor,push]
      using (Willow.report [] (push a) (push b::List.replicate n keep) i both).2
  have v : occupied (launch (board (waitFor n a b) i both) (n+2) 1) ↔ b=true := by
    simpa only [List.cons_append,List.nil_append,List.length_cons,List.length_replicate,
      List.length_nil,waitFor,push] using (Willow.report [push a] (push b) (List.replicate n keep) i both).2
  refine ⟨u,v,?_⟩
  rw [u,v,(waitFor.report n a b i).1.1,Bool.and_eq_true]

theorem waitFor.retained (n k : Nat) (a b : Bool) (i : Slot) (l : k≤n) :
    let z := slot (board (waitFor n a b) i both) (n+2) (k+2)
    z 4=a ∧ z 7=b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  have h := stored (waitFor k a b) (List.replicate m keep) i both
  dsimp only at h
  rw [waitFor.value,pair.left,pair.right] at h
  simpa only [waitFor,List.cons_append,List.replicate_append_replicate,
    List.length_cons,List.length_replicate] using h

end Rule30.HiddenTile.Willow
