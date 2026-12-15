import Rule30.MotorSearchData

/-! Blank pairs continue on the very same board. No stage is reloaded
from outside the evolving automaton. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
open Signal (heard)

private theorem state_add (x m n : Nat) : state x (m+n)=state (state x n) m := by
  induction n generalizing x with
  | zero => rw [Nat.add_zero];rfl
  | succ n ih =>
    rw [Nat.add_succ]
    exact ih (payload x)

private theorem travelled {x m n : Nat} (h : runs x (m+n)) :
    runs (state x n) m := by
  intro i hi
  rw [←state_add]
  exact h (i+n) (by omega)

theorem occupied_iff (p : Pair) : occupied p=true ↔ p≠blank := by
  obtain ⟨l,r⟩ := p
  cases l <;> cases r <;> decide

theorem third (c : Pair) (u : Nat) : Reads (state (boot blank blank c u) 83) [c] := by
  have h := (at83 c u).2
  exact Reads.last (matching h) (.inr rfl) (terminal h (.inr rfl))

theorem second (b c : Pair) (u : Nat) : Reads (state (boot blank b c u) 44) [b,c] := by
  have h := (at44 b c u).2
  by_cases e : b=blank
  · subst b
    apply Reads.more (k:=39) (matching h) rfl (by decide) (travelled (at83 c u).1)
    rw [←state_add]
    exact third _ _
  have q := (occupied_iff b).mpr e
  exact Reads.last (matching h) (.inl q) (terminal h (.inl q))

theorem first (a b c : Pair) (u : Nat) : Reads (state (boot a b c u) 7) [a,b,c] := by
  have h := (at7 a b c u).2
  by_cases e : a=blank
  · subst a
    apply Reads.more (k:=37) (matching h) rfl (by decide) (travelled (at44 b c u).1)
    rw [←state_add]
    exact second _ _ _
  have q := (occupied_iff a).mpr e
  exact Reads.last (matching h) (.inl q) (terminal h (.inl q))

/-- Site zero uses only the bits at offsets 0, 1 and 11 from any tick.
It needs no knowledge of the reset count, data or program phase. -/
theorem autonomous (a b c : Pair) (u : Nat) :
    heard (launch a b c u) ↔ answer [a,b,c]=true :=
  (skip (j:=19) (by decide) (at7 a b c u).1).trans ((first a b c u).correct (by decide))

def length (a b c : Pair) : Nat :=
  if occupied a then 7 else if occupied b then 44 else if occupied c then 83 else 85

private theorem ended {x : Nat} {p : Pair} (h : Aligned x p) (on : occupied p=true) :
    enabled x=false := by
  have m : enabled x=(!occupied p) := congrArg (fun w => w.2.2.1) h
  rw [m,on];rfl

private theorem empty (u : Nat) :
    let v := boot blank blank blank u
    runs v 85 ∧ enabled (state v 85)=false := by
  have h := at83 blank u
  have q := exhaust h.2
  dsimp only
  constructor
  · intro i hi
    by_cases e : i<83
    · exact h.1 i e
    have bound : i=0+83 ∨ i=1+83 := by omega
    rcases bound with rfl|rfl
    · exact q.1
    rw [state_add]
    exact q.2.1
  rw [show (85:Nat)=2+83 by decide,state_add]
  exact q.2.2

theorem count (a b c : Pair) (u : Nat) :
    let v := boot a b c u
    let k := length a b c
    runs v k ∧ enabled (state v k)=false := by
  dsimp only [length]
  split
  · rename_i ha
    have r := at7 a b c u
    exact ⟨r.1,ended (matching r.2) ha⟩
  rename_i ha
  have ea : a=blank := Decidable.byContradiction fun n => ha ((occupied_iff _).mpr n)
  subst a
  split
  · rename_i hb
    have r := at44 b c u
    exact ⟨r.1,ended (matching r.2) hb⟩
  rename_i hb
  have eb : b=blank := Decidable.byContradiction fun n => hb ((occupied_iff _).mpr n)
  subst b
  split
  · rename_i hc
    have r := at83 c u
    exact ⟨r.1,ended (matching r.2) hc⟩
  rename_i hc
  have ec : c=blank := Decidable.byContradiction fun n => hc ((occupied_iff _).mpr n)
  subst c
  exact empty u

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
