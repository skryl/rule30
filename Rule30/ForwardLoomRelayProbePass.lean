import Rule30.ForwardLoomRelayProbeTrial

/-! Two literal passes over the suffix following the first one.
A mismatch in the alternating sequence stays in A. Otherwise the
second pass checks the parity needed to close the cycle. -/
namespace Rule30.ForwardLoom.RelayAll.Probe
open Switch (Command State applyTo)

def parity : Word → Bool
  | [] => false
  | b::w => b ^^ parity w

def rebase : Command := fun s => if s=.first then .first else .second

def tick (b : Bool) : Command
  | .first => .first
  | .second => tag b
  | .third => tag (!b)

def second (w : Word) := w.map tick

def both (p : Phase) (w : Word) := control p w ++ rebase :: (second w ++ [check true])

theorem track (p : Phase) (q : Bool) (w : Word) :
    value q (writes p w)=.first ∨ value q (writes p w)=tag (q ^^ parity w) := by
  induction w generalizing p q with
  | nil => cases q <;> exact .inr rfl
  | cons b w ih =>
    rw [writes,parity]
    cases b
    · simpa using ih (p+1) q
    rw [if_pos rfl]
    by_cases h : decide (p=2)=q
    · rw [h,paired,show (q ^^ (true ^^ parity w))=((!q) ^^ parity w) by
        cases q <;> cases parity w <;> decide]
      exact ih (p+1) (!q)
    rw [Bool.eq_not_of_ne h,wrong]
    exact .inl rfl

theorem tally (q : Bool) (w : Word) :
    (second w).foldl applyTo (tag q)=tag (q ^^ parity w) := by
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons b w ih =>
    rw [second,List.map_cons,List.foldl_cons,applyTo,
      show tick b (tag q)=tag (q ^^ b) by cases q <;> cases b <;> rfl]
    rw [parity,←Bool.xor_assoc]
    exact ih _

theorem fixed (w : Word) : (second w).foldl applyTo .first=.first := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

def hazard : State → Word → Prop
  | .first,_ => True
  | .second,w => value false w≠tag true
  | .third,w => value true w≠tag false

theorem given (q : Bool) (w : Word) :
    hazard (tag q) w ↔ value q w≠tag (!q) := by cases q <;> rfl

theorem replay (p : Phase) (w : Word) (s : State) :
    runTest (both p w) s ↔ direct p w=true ∨ hazard s (writes p w) := by
  rw [runTest,both,List.foldl_append,folded,List.foldl_cons,List.foldl_append,
    List.foldl_cons,List.foldl_nil,applyTo,applyTo]
  have a : check true ((second w).foldl applyTo (rebase .first))=.first := by
    change check true ((second w).foldl applyTo .first)=.first
    rw [fixed]
    rfl
  cases direct p w
  · rw [if_neg (by decide),or_iff_right (by decide)]
    rcases (show s=.first ∨ ∃ q,s=tag q by
      cases s
      · exact .inl rfl
      · exact .inr ⟨false,rfl⟩
      · exact .inr ⟨true,rfl⟩) with rfl|⟨q,rfl⟩
    · rw [hold]
      exact iff_of_true a trivial
    rw [given]
    change check true ((second w).foldl applyTo (rebase (value q (writes p w))))=.first ↔ _
    rcases track p q w with h|h
    · rw [h]
      exact iff_of_true a (by cases q <;> decide)
    rw [h,show rebase (tag (q ^^ parity w))=tag false by cases (q ^^ parity w) <;> rfl,tally]
    cases q <;> cases parity w <;> decide
  rw [if_pos rfl]
  exact iff_of_true a (.inl rfl)

end Rule30.ForwardLoom.RelayAll.Probe
