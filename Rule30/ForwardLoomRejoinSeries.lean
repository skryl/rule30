import Rule30.ForwardLoomRejoinSwap

/-! Example continuations with unbounded numbers of both
vacancies and subsequent generated 0001 writes. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam

def series (d n : Nat) := zeros d ++ List.replicate n true

theorem waiting (b : Bool) (d : Nat) : Trail b (zeros d) (!b) b.toNat := by
  induction d with
  | zero => exact .start
  | succ d ih =>
    have h := (ih.snoc (c:=false) rfl).snoc (c:=false) rfl
    rw [block]
    rw [List.append_assoc] at h
    simp only [turn,if_neg (by decide : ¬false=true),Bool.not_not] at h
    exact h

theorem many (d n : Nat) : Trail false (series d n) true n := by
  induction n with
  | zero =>
    rw [series,List.replicate_zero,List.append_nil]
    exact waiting _ _
  | succ n ih =>
    rw [series,List.replicate_succ',←List.append_assoc]
    exact ih.snoc (c:=true) rfl

theorem named (b : Bool) (d n : Nat) :
    verdict b (series d n)=if b then some (2*d) else none := by
  have wait (q : Bool) (v : Word) (d : Nat) :
      first q (zeros d++v)=(first q v).map (fun i => 2*d+i) := by
    induction d with
    | zero => simp [zeros]
    | succ d ih =>
      rw [zeros,show 2*(d+1)=2*d+1+1 by omega,List.replicate_succ,List.replicate_succ,
        List.cons_append,List.cons_append,first]
      simp only [Seam.hit,Bool.false_and,Bool.false_eq_true,if_false,turn,Bool.not_not,first]
      rw [←zeros,ih]
      cases first q v <;> simp <;> omega
  rw [verdict,series,wait]
  cases b
  · have e : first true (List.replicate n true)=none := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,first]
        change Option.map Nat.succ (first true (List.replicate n true))=none
        rw [ih];rfl
    rw [show (!false)=true by rfl,e];rfl
  have e : first false (List.replicate n true)=some 0 := by cases n <;> rfl
  rw [show (!true)=false by rfl,e];rfl

end Rule30.ForwardLoom.Rejoin
