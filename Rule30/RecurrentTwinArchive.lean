import Rule30.RecurrentTwinBoard

/-!
A common sparse checkpoint for past, present and growing records.
In an ordinary run every pair, including the newest one, reports
its own gate on the same physical row 37 ticks later. In the
diagnostic copy the older records report the values actually sent.
-/
namespace Rule30.Recurrent.Twin
open Couple (Pair both quiet route)

theorem past (cs : List Pair) (a b : Bool) (h : Edits) (n i : Nat) (lt : i < n) :
    let z := test sparse cs a b h n
    let f := history cs a b h (i+1)
    record sparse z i = current (route i) (digit cs i) (history cs a b h i) (h.pair i) ∧
    readout sparse z i = f ∧ Ruler.frame z 37 (lamp sparse i) = f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ n) with le|eq
    · have v := old_region cs a b h le
      dsimp only
      rw [v.record,v.read,v.report]
      exact ih le
    subst n
    have u := last_region cs a b h i
    have q := clear cs a b h i
    have v := intervention sparse cs a b h i
    have r := (both_controls sparse cs a b h i).1.marked (h.pair i)
    rw [← here] at r
    dsimp only
    rw [u.record,u.read,u.report,direct _ _ _ q,displayed _ _ _ _ q r,revised _ _ _ q]
    exact ⟨v.1,v.2.2.1,v.2.2.1⟩

theorem right_change (z : Row) (j : Int) (e : Bool) (t : Nat) :
    Ruler.frame (Dual.mark z j e) t j = (Ruler.frame z t j ^^ e) := by
  cases e
  · simp [Dual.mark]
  · have v : Rightmost (Dual.mark z j true) z j := by
      refine ⟨by simp [Dual.mark,toggle],?_⟩
      intro k hk
      exact if_neg (by omega : k ≠ j)
    have same := (Ruler.front v t).1
    revert same
    cases Ruler.frame (Dual.mark z j true) t j <;> cases Ruler.frame z t j <;> decide

theorem drive_target (z : Row) (i : Nat) (r : Bool) (b : Line.Blank z) :
    drive sparse z i r (cell sparse i) = (z (cell sparse i) ^^ r) := by
  have := enough sparse i
  unfold drive
  rw [right_change,← Ruler.add,Nat.add_sub_of_le (by omega),preserves b _ _ (bounds i).2.1]

theorem saved (cs : List Pair) (a b : Bool) (h : Edits) (n i : Nat) (lt : i < n) :
    test sparse cs a b h n (cell sparse i) = ((digit cs i).2 ^^ h.result i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ n) with le|eq
    · rw [old_region cs a b h le _ (bounds i).2.1,ih le]
    subst n
    rw [last_region cs a b h i _ (bounds i).2.1,
      drive_target _ _ _ (clear cs a b h i),test_target]

theorem history_correct (cs : List Pair) (a b : Bool) (i : Nat) :
    history cs a b none i = state cs a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history,ih,sent,show none.pair i = quiet by rfl,show none.result i = false by rfl,
      quiet_result,tag_correct,Bool.xor_false,state]

theorem together (cs : List Pair) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    let z := board sparse cs a b n
    record sparse z i = source (route i) (digit cs i) (state cs a b i) ∧
    readout sparse z i = state cs a b (i+1) ∧
    Ruler.frame z 37 (lamp sparse i) = state cs a b (i+1) := by
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · have u := past cs a b none n i lt
    dsimp only at u
    rw [unedited_test,history_correct,history_correct,show none.pair i = quiet by rfl,
      quiet_result] at u
    exact u
  subst n
  have t := (transfers sparse cs a b i).1
  have h := (alive sparse cs a b i).report
  unfold zoom at h
  rw [Line.translated_right] at h
  change Ruler.frame _ 37 (lamp sparse i) = (board sparse cs a b i (cell sparse i) ^^
    law (record sparse (board sparse cs a b i) i)) at h
  rw [target,contact,tag_correct] at h t
  exact ⟨contact _ _ _ _ _,t,h⟩

theorem retained (cs : List Pair) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    board sparse cs a b n (cell sparse i) = (digit cs i).2 := by
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · have u := saved cs a b none n i lt
    rwa [unedited_test,show none.result i = false by rfl,Bool.xor_false] at u
  subst n
  exact target _ _ _ _ _

theorem archive (cs : List Pair) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    let z := board sparse cs a b n
    let p := (z (low sparse i),z (high sparse i))
    let f := Ruler.frame z 37 (lamp sparse i)
    (decode (route i) p,z (cell sparse i)) = digit cs i ∧ p.2 = state cs a b i ∧
      f = (z (cell sparse i) ^^ law p) ∧ f = state cs a b (i+1) := by
  obtain ⟨r,_,u⟩ := together cs a b n i le
  rw [actual] at r
  have d := decoded (route i) (digit cs i) (state cs a b i)
  dsimp only
  rw [r,u,tag_correct,retained _ _ _ _ _ le,d.1]
  exact ⟨rfl,(congrArg Prod.snd r).trans d.2,rfl,rfl⟩

theorem gates (cs : List Pair) (a b : Bool) (n i : Nat) (lt : i < n) :
    let z := board sparse cs a b n
    Ruler.frame z 37 (lamp sparse i) = z (high sparse (i+1)) := by
  exact (together cs a b n i (by omega)).2.2.trans (archive cs a b n (i+1) lt).2.1.symm

end Rule30.Recurrent.Twin
