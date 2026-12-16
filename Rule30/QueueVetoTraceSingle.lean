import Rule30.QueueVetoTraceVerdict

/-! Identify a single toggled write with an ordinary one-cell diagnostic
on a fresh copy of the complete physical orbit. -/
namespace Rule30.QueueVeto.Frontier.Trace
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Duet (change)

def edit (x : Row) (s : Nat) (j : Int) (t : Nat) :=
  if t<s then run x t else run (change (run x s) j true) (t-s)

def once (k m : Nat) (late : Bool) : Edits :=
  List.replicate k (false,false) ++ (!late,late)::List.replicate m (false,false)

def delay (late : Bool) : Nat := if late then 9 else 2

theorem counts (k m : Nat) (late : Bool) :
    (once k m late).length=k+m+1 ∧ score (once k m late)=true := by
  constructor
  · simp [once,Nat.add_assoc]
  have f : score (List.replicate m (false,false))=false := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,score,ih]
  unfold once
  induction k with
  | zero => cases late <;> simp [score,f]
  | succ k ih => simp [List.replicate_succ,score,ih]

theorem delayed (x : Row) (s u t : Nat) (j : Int) :
    edit x (s+u) j t=if t<s then run x t else edit (run x s) u j (t-s) := by
  unfold edit
  split
  · split
    · rfl
    split
    · rw [←run_add,Nat.add_sub_of_le (by omega)]
    omega
  rw [if_neg (by omega),if_neg (by omega),run_add,show t-(s+u)=t-s-u by omega]

theorem single (x : Row) (j : Int) (k m : Nat) (late : Bool) (t : Nat) :
    cycle x j (once k m late) t=
      edit x (9*k+delay late) (j-7*↑k-7) t := by
  induction k generalizing x j t with
  | zero =>
    simp only [once,List.replicate_zero,List.nil_append,Nat.mul_zero,Nat.zero_add,
      Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    rw [cycle,edit]
    cases late <;> simp only [delay,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      if_true,if_false] <;> split
    · rfl
    · split
      · rfl
      rw [idle]
      change run (run (change (run x 2) _ true) 7) (t-9)=_
      rw [←run_add,show 7+(t-9)=t-2 by omega]
    · rw [if_pos (by omega)]
    · split
      · change run (run x 2) (t-2)=_
        rw [←run_add,Nat.add_sub_of_le (by omega)]
      rw [idle]
      change run (change (run (run x 2) 7) _ true) _=_
      rw [←run_add]
  | succ k ih =>
    rw [show once (k+1) m late=(false,false)::once k m late by
      simp only [once,List.replicate_succ,List.cons_append],cycle,
      show 9*(k+1)+delay late=9+(9*k+delay late) by omega,delayed]
    split
    · rw [if_pos (by omega)]
    split
    · change run (run x 2) (t-2)=_
      rw [←run_add,Nat.add_sub_of_le (by omega)]
    rw [ih,show j-7-7*↑k-7=j-7*↑(k+1:Nat)-7 by omega]
    change edit (run (run x 2) 7) _ _ _=_
    rw [←run_add]

end Rule30.QueueVeto.Frontier.Trace
