import Rule30.BobbinLogicReturnSubst

/-! Reversing a strictly expanding binary substitution needs count
determinant zero modulo five. This applies to arbitrary noncommuting
blocks of symbols. It does not require the forward substitution to
be realizable. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
open Action (act below)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {a b c d s : Tape} {u v : Word}

private theorem through (e : a ++ c=c ++ a) (f : b ++ c=c ++ b) (w : Word) :
    expand a b w ++ c=c ++ expand a b w := by
  induction w with
  | nil => simp [expand]
  | cons i w ih =>
    cases i
    · change a ++ expand a b w ++ c=c ++ (a ++ expand a b w)
      rw [List.append_assoc,ih,←List.append_assoc,e,List.append_assoc]
    change b ++ expand a b w ++ c=c ++ (b ++ expand a b w)
    rw [List.append_assoc,ih,←List.append_assoc,f,List.append_assoc]

theorem commute (e : a ++ b=b ++ a) (u v : Word) :
    expand a b u ++ expand a b v=expand a b v ++ expand a b u :=
  through (through rfl e.symm v).symm (through e rfl v).symm u

theorem span (u : Word) (a b : Tape) :
    (expand a b u).length=u.count false*a.length+u.count true*b.length := by
  induction u with
  | nil => simp [expand]
  | cons i u ih =>
    cases i
    · change (a ++ expand a b u).length=_
      simp [List.count_cons,List.length_append,ih,Nat.succ_mul]
      omega
    change (b ++ expand a b u).length=_
    simp [List.count_cons,List.length_append,ih,Nat.succ_mul]
    omega

private theorem total (u : Word) : u.count false+u.count true=u.length := by
  induction u with
  | nil => rfl
  | cons i u ih => cases i <;> simp [List.count_cons] <;> omega

private theorem used (e : Separates u v) :
    0<u.count false+v.count false ∧ 0<u.count true+v.count true := by
  have f (x : Digit) : x*0=0 ∧ 0*x=0 := by decide +revert
  have g : phase 0=0 := rfl
  constructor
  · by_cases j : 0<u.count false+v.count false
    · exact j
    have q (w : Word) (z : w.count false=0) : degree w 1 0=0 := by
      rw [degree,z,g,(f 1).2,(f _).1];rfl
    have d := (e 1 0 (q _ (by omega)) (q _ (by omega))).1
    exact False.elim ((show (1 : Digit)≠0 by decide) d)
  by_cases j : 0<u.count true+v.count true
  · exact j
  have q (w : Word) (z : w.count true=0) : degree w 0 1=0 := by
    rw [degree,z,g,(f 1).2,(f _).1];rfl
  have d := (e 0 1 (q _ (by omega)) (q _ (by omega))).2
  exact False.elim ((show (1 : Digit)≠0 by decide) d)

theorem larger (e : Separates u v) (l : 2<u.length+v.length)
    (z : a ++ b≠b ++ a) :
    a.length+b.length < (expand a b u).length+(expand a b v).length := by
  have pos {x y : Tape} (e : x ++ y≠y ++ x) : 0<x.length := by
    cases x with
    | nil => simp at e
    | cons i x => simp
  have q := pos z
  have t := pos (Ne.symm z)
  have d := total u
  have f := total v
  obtain ⟨s,r⟩ := used e
  have g : a.length+b.length <
      (u.count false+v.count false)*a.length + (u.count true+v.count true)*b.length := by
    by_cases k : 2≤u.count false+v.count false
    · have := Nat.mul_le_mul_right a.length k
      have := Nat.le_mul_of_pos_left b.length r
      omega
    have := Nat.le_mul_of_pos_left a.length s
    have := Nat.mul_le_mul_right b.length (show 2≤u.count true+v.count true by omega)
    omega
  rw [Nat.add_mul,Nat.add_mul] at g
  rw [span,span]
  omega

/-- A decoder with the same entrance and exit phases on each block. -/
def Inverts (s a b : Tape) (u v : Word) :=
  Sends s (expand a b u) s a ∧ Sends s (expand a b v) s b

theorem descend (q : Separates u v) (l : 2<u.length+v.length)
    (x : a ++ b≠b ++ a) (e : Inverts s a b u v) :
    ∃c d,c ++ d≠d ++ c ∧ Inverts s c d u v ∧ c.length+d.length<a.length+b.length := by
  obtain ⟨i,j⟩ := neutral q e.1.1 e.2.1
  have h := (distribute i j u).symm.trans e.1.2
  have k := (distribute i j v).symm.trans e.2.2
  have z : below a s ++ below b s≠below b s ++ below a s := by
    intro same
    have r := commute same u v
    rw [h,k] at r
    exact x r
  refine ⟨below a s,below b s,z,?_,?_⟩
  · rw [Inverts,h,k]
    exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  have p := larger q l z
  rwa [h,k] at p

theorem obstruction (q : Separates u v) (l : 2<u.length+v.length)
    (z : a ++ b≠b ++ a) : ¬Inverts s a b u v := by
  intro e
  generalize k : a.length+b.length=n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    obtain ⟨c,d,g,f,r⟩ := descend q l z e
    exact ih _ (Nat.lt_of_lt_of_eq r k) g f rfl

/-- The integer count matrix must be singular modulo five. -/
theorem necessary (e : Inverts s a b u v) (z : a ++ b≠b ++ a)
    (l : 2<u.length+v.length) :
    phase (u.count false)*phase (v.count true)=phase (u.count true)*phase (v.count false) := by
  apply Classical.byContradiction
  intro ne
  exact obstruction (Independent.separates ne) l z e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst
