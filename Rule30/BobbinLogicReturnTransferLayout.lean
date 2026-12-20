import Rule30.BobbinLogicReturnTransferEdge

/-! Even if a changing register overlaps several fields of the
transfer machine, a single variable repetition count cannot encode
both a zero and a positive transfer state. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer.Edge
open Action (rep)
open Reel (ticks)
set_option Elab.async false

/-- Count fours after the last three, retaining the input count
if the word contains neither. -/
def since (n : Nat) : Tape → Nat
  | [] => n
  | i::w => since (if i=3 then 0 else if i=4 then n+1 else n) w

theorem plus (n : Nat) (v w : Tape) :
    since n (v++w)=since (since n v) w := by
  induction v generalizing n with
  | nil => rfl
  | cons i v ih => rw [List.cons_append,since,since,ih]

theorem ones (n j : Nat) : since n (ticks 1 j)=n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ticks,Action.rep.back,plus,←ticks,ih]
    rfl

theorem ignored (n j : Nat) {w : Tape} (e : safe w) :
    since n (pad j w)=n := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [pad,List.flatMap_cons,←pad,plus,plus,ones]
    rcases e i (List.mem_cons_self ..) with rfl|rfl <;>
      exact ih (fun i h => e i (List.mem_cons_of_mem _ h))

theorem score (n : Nat) (d : Tape) (x m : Nat) (s : State) :
    since n (state d x m s).ones=since n d+1 := by
  rw [state]
  dsimp only
  rw [plus,store,ignored _ _ (safe_banks _),plus,block,plus,ones]
  rfl

def Represents (y : Nat) (w : Tape) :=
  ∃d x m s,ready d y ∧ w=(state d x m s).ones

variable {u v w d : Tape} {y : Nat}

theorem zero (h : Represents 0 w) : (∃b,w=4::b) ∧ ∀n,since n w=7 := by
  obtain ⟨d,x,m,s,g,rfl⟩ := h
  have e : d=trigger := g.2
  subst d
  refine ⟨⟨_,rfl⟩,fun n => ?_⟩
  rw [score]
  rfl

theorem positive (h : Represents (y+1) w) : (∃b,w=3::b) ∧ ∀n,since n w=1 := by
  obtain ⟨d,x,m,s,g,rfl⟩ := h
  obtain ⟨⟨a,e⟩,⟨b,f⟩⟩ := both g
  constructor
  · rw [e]
    exact ⟨_,rfl⟩
  intro n
  rw [score,f,plus]
  rfl

theorem separate (h : Represents 0 (d++u)) (g : Represents (y+1) (d++v)) :
    d=[] := by
  obtain ⟨b,l⟩ := (zero h).1
  obtain ⟨a,r⟩ := (positive g).1
  cases d with
  | nil => rfl
  | cons i d =>
    have e : i=4 := (List.cons.inj l).1
    have f : i=3 := (List.cons.inj r).1
    cases e.symm.trans f

theorem insert (h : Represents 0 (u++v)) (g : Represents (y+1) (u++d++v)) :
    False := by
  rw [List.append_assoc] at g
  have b := separate h g
  subst u
  rw [List.nil_append] at h g
  have e := (positive g).2 0
  rw [plus,(zero h).2] at e
  cases e

theorem delete (h : Represents 0 (u++d++v)) (g : Represents (y+1) (u++v)) :
    False := by
  rw [List.append_assoc] at h
  have b := separate h g
  subst u
  rw [List.nil_append] at h g
  have e := (zero h).2 0
  rw [plus,(positive g).2] at e
  cases e

theorem whole (l w r : Tape) (j k : Nat)
    (h : Represents 0 (l++rep w j++r)) (g : Represents (y+1) (l++rep w k++r)) :
    False := by
  rcases Nat.le_total j k with e|e
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Action.rep.add,←List.append_assoc] at g
    exact insert h g
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Action.rep.add,←List.append_assoc] at h
  exact delete h g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer.Edge
