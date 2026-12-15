import Rule30.TwoQuickPulse
import Rule30.QuickIslandsSignalOnly

/-!
An observer at site 1 reads 11100 followed by one answer bit.
Site 2 signals positive answers with 10100. The tests scan every
tick, including windows straddling physical instruction boundaries.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

def Ends (w : Script) := ∀ i, (lane w i).second=true ↔ i+1=w.length

theorem Ends.push {w : Script} (a : Ends w) (b : Bool) (h : 0<w.length) :
    Ends (toggle b::w) := by
  intro i
  cases i with
  | zero =>
    rw [show lane (toggle b::w) 0=toggle b by rfl,List.length_cons]
    exact iff_of_false (by cases b <;> decide) (by omega)
  | succ i =>
    rw [show lane (toggle b::w) (i+1)=lane w i by rfl,a,List.length_cons]
    omega

theorem Ends.check : Ends [check] := by
  intro i
  cases i with
  | zero => exact iff_of_true rfl rfl
  | succ i =>
    rw [ended _ (by simp)]
    exact iff_of_false (by decide) (by simp)

def Last (w : Script) := Ends w ∧ 0<w.length

theorem Last.push {w : Script} (a : Last w) (b : Bool) :
    Last (toggle b::w) := ⟨a.1.push b a.2,by simp⟩

theorem Last.count (i : Nat) : Last (countdown i) := by
  induction i with
  | zero => exact ⟨Ends.check,by decide⟩
  | succ i ih => exact ih.push true

theorem Last.plain {w : Script} (a : Last w) (i : Nat) : Last (plain i w) := by
  induction i with
  | zero => exact a
  | succ i ih => exact (ih.push true).push true

theorem Last.loans {w : Script} (a : Last w) (i : Nat) : Last (loans i w) := by
  induction i with
  | zero => exact a
  | succ i ih => exact ((ih.push true).push false).push true

theorem lastOp (x y i : Nat) :
    (lane (script x y) i).second=true ↔ i=(script x y).length-1 := by
  have a : Last (script x y) := by
    unfold script body send ret
    exact (((((((Last.count _).push false).loans _).plain _).push false).plain _).push _)
  rw [a.1]
  have l := a.2
  omega

theorem header (x y t : Nat) :
    Signal.announced (run (board x y)) t=true ↔ t+4=date x y := by
  rw [Signal.parse (Signal.normal (installed x y)),date]
  simp only [lastOp,exists_eq_left]
  omega

theorem hit (x y t : Nat) :
    Signal.hit (run (board x y)) t=true ↔ t+4=date x y ∧ (x+y)%2=0 := by
  rw [Signal.physical_hit (installed x y),pulse]

theorem message (x y t : Nat) (b : Bool) :
    Signal.message (run (board x y)) t b ↔
      t+4=date x y ∧ b=(!odd (x+y)) := by
  have a := Signal.same_hit (Signal.normal (installed x y)) t
  rw [Signal.message,header,hit] at a
  rw [Signal.message,header]
  by_cases e : t+4=date x y
  · simp only [e,true_and] at a ⊢
    have q : run (board x y) (t+5) 1=(!odd (x+y)) := by
      apply Bool.eq_iff_iff.mpr
      rw [a,odd]
      simp;omega
    rw [q,eq_comm]
  simp [e]

theorem read_halt (x y : Nat) :
    (∃ t, Signal.message (run (board x y)) t true) ↔
      Halts (Two.step program) (stopped program) (source x y) := by
  rw [Signal.either_column (installed x y),correct,encoded]

theorem silent_op (x y i : Nat) (l : i<(script x y).length-1) :
    (lane (script x y) i).second=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,lastOp]
  omega

/-- Each silent slot, including the initial Y decision and every
late debit, admits an isolated inversion of site 7 at sub-tick 60.
At column 1 exactly one bit in the entire spacetime history changes. -/
theorem one_bit (x y i t : Nat) (l : i<(script x y).length-1) :
    Signal.switched (board x y) (240*i+60) t 1≠run (board x y) t 1 ↔
      t=date x y+1 := by
  have h := installed x y
  rw [Signal.only h (Signal.post_write h (silent_op x y i l)),Signal.reply,date]
  simp only [lastOp]
  exact ⟨fun ⟨k,_,a,b⟩ => by omega,fun p => ⟨_,Nat.le_of_lt l,rfl,by omega⟩⟩

theorem switched (x y i t : Nat) (b : Bool) (l : i<(script x y).length-1) :
    Signal.message (Signal.switched (board x y) (240*i+60)) t b ↔
      t+4=date x y ∧ b=odd (x+y) := by
  have h := installed x y
  rw [Signal.alternative h (Signal.post_write h (silent_op x y i l)),message]
  by_cases e : t+4=date x y
  · rw [if_neg (by unfold date at e;omega)]
    cases b <;> cases odd (x+y) <;> simp
  simp [e]

end Rule30.Two.Quick
