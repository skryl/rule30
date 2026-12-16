import Rule30.PentaSpliceSignalCode
import Rule30.PentaSpliceChimeEdit

/-! A diagnostic replacement of one generated wire, with
ordinary transitions resumed immediately. The independent
reference is the sequence tested by the Chime cursor. -/
namespace Rule30.Penta.Splice.Signal.Fork
open Chime
set_option Elab.async false
variable {u : Source} {d c : Bool} {i k : Nat}

def event (u : Source) (d : Bool) (i : Nat) (c : Bool) (k : Nat) :=
  u.test (Edit.seen u.tape d i c k)

def tally (u : Source) (d : Bool) (i : Nat) (c : Bool) : Nat → Bool
  | 0 => false
  | k+1 => tally u d i c k || event u d i c k

def rerun (u : Source) (d : Bool) (i : Nat) (c : Bool) (k : Nat) : Option Bool :=
  if tally u d i c k then none else some (Edit.reg u.tape d i c k)

theorem counted (u : Source) (d : Bool) (i : Nat) (c : Bool) (k : Nat) :
    tally u d i c k=true ↔ ∃j,j<k ∧ event u d i c j=true := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [tally,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,l,v⟩|v)
      · exact ⟨j,by omega,v⟩
      exact ⟨k,by omega,v⟩
    rintro ⟨j,l,v⟩
    by_cases e : j=k
    · subst j;exact Or.inr v
    exact Or.inl ⟨j,by omega,v⟩

theorem start (h : u.Clear d i) (c : Bool) :
    tally u d i c i=false := by
  by_cases q : tally u d i c i=true
  · obtain ⟨j,l,v⟩ := (counted ..).mp q
    rw [event,Edit.seen,if_neg (by omega),Edit.same (Nat.le_of_lt l)] at v
    exact False.elim (Bool.false_ne_true ((h j l).symm.trans v))
  exact Bool.eq_false_iff.mpr q

theorem setNow (h : u.Clear d i) (c : Bool) :
    rerun u d i c (i+1)=update u i (some c) := by
  rw [rerun,tally,start h,event,Edit.seen,if_pos rfl,
    Edit.reg,if_pos rfl,update,Bool.false_or]
  rfl

theorem later (l : i<k) (u : Source) (d c : Bool) :
    rerun u d i c (k+1)=advance u k (rerun u d i c k) := by
  rw [rerun,tally,rerun,event,Edit.seen,if_neg (show k≠i by omega),Edit.reg,if_neg (show k≠i by omega)]
  cases tally u d i c k
  · rfl
  rfl

theorem done (u : Source) (d : Bool) (i : Nat) (c : Bool) (k : Nat) :
    (rerun u d i c k).isNone=tally u d i c k := by
  rw [rerun];split <;> simp_all

end Rule30.Penta.Splice.Signal.Fork
