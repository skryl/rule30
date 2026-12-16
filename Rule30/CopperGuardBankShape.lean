import Rule30.CopperGuardBankResult

/-!
All programs of the same table length use the same instruction
shape and strobe period. The exact number of literal appendant bits
is 5m² + 12m + 1. Computing only part of the polarity sweep suffices
to independently replay the whole suffix above a selected cut.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Pulse (Word)

theorem outputSize (b : Bool) (y : Word) : (output b y).length=5*y.length+4 := by
  simp [output,(length y).2,finish]

theorem volume (t : Word) : 2*room t=5*t.length*t.length+7*t.length := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    have l : room (b::t)=5*t.length+4+2+room t := by
      rw [room,extra,List.length_append,List.length_append,outputSize]
      rfl
    rw [l,List.length_cons]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem compact (t : Word) : (stages t).flatten.length=room t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    unfold room at *
    simp [stages,extra,ih]

theorem headerLength (t : Word) : span t=5*t.length*t.length+12*t.length+1 := by
  have a (m : Nat) : (List.replicate m ([]:Word)).flatten=[] := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.flatten_cons,ih,List.nil_append]
  rw [span,Queue.Fast.raw,table,rules,List.flatten_append,List.flatten_cons,blank,a,
    List.append_nil,List.length_append,compact,crown,List.length_replicate,width,finish]
  have := volume t
  omega

theorem sameStages {t u : Word} (e : t.length=u.length) :
    (stages t).map List.length=(stages u).map List.length := by
  induction t generalizing u with
  | nil =>
    cases u
    · rfl
    simp at e
  | cons b t ih =>
    cases u with
    | nil => simp at e
    | cons c u =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      simp [stages,outputSize,ih e,e]

theorem fixed {t u : Word} (e : t.length=u.length) :
    Queue.Fast.shape (program t)=Queue.Fast.shape (program u) ∧ period t=period u := by
  have h : room t=room u := by
    have a := volume t
    rw [e] at a
    have := volume u
    omega
  constructor
  · simp only [Queue.Fast.shape,table,rules,List.map_append,List.map_cons,sameStages e,
      crown,List.length_replicate,width,finish,blank,h,e]
  simp [period,power,halves,headerLength,e]

theorem truncated (c : Clock) (k m j : Nat) (a : k<m) (u : Int) (l : c.tap (k+1)≤u) :
    c.row (adjust c m+j) u=c.row (adjust c (k+1)+j) u := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|s
    · rfl
    rw [adjust]
    split
    · exact ih s
    have g := c.decreasing (Nat.succ_lt_succ s)
    rw [Nat.add_right_comm,(c.front _ _).2 _ (Int.lt_of_lt_of_le g l),ih s]

end Rule30.Copper.GuardBank
