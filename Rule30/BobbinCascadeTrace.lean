import Rule30.BobbinCascadeCut
import Rule30.ForwardLoomBobbinCompare

namespace Rule30.ForwardLoom.Bobbin.Fifo.Cascade
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def run (q : Queue) : Nat → Queue
  | 0 => q
  | i+1 => tick (run q i)

theorem add (s : Queue) (n k : Nat) : run s (n+k)=run (run s n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,run,ih,run]

theorem batch (p u v : Tape) :
    run ⟨p,u++v⟩ u.length=⟨act u p,v++below u p⟩ := by
  induction u generalizing p v with
  | nil =>
    have b : below [] p=[] := by
      induction p with
      | nil => rfl
      | cons p _ ih => exact ih
    rw [List.nil_append,List.length_nil,run,b,List.append_nil,Action.none]
  | cons r u ih =>
    rw [List.length_cons,Nat.add_comm,add,List.cons_append,run,run]
    change run ⟨act [r] p,(u++v)++below [r] p⟩ _=_
    rw [List.append_assoc,ih]
    rw [show r::u=[r]++u by rfl,Action.append,Action.below.product,List.append_assoc]

theorem sweep (n : Nat) (s : State) :
    run (stack (n+1) s) s.ones.length=stack (n+1) (turn s) := by
  rcases s with ⟨q,w⟩
  have e := cut n q w []
  rw [List.append_nil] at e
  have g : emit q w [] = turn ⟨q,w⟩ := rfl
  rw [g] at e
  rw [e,stack,batch]
  rfl

def date (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => date s k+(turns s k).ones.length

theorem atDate (n : Nat) (s : State) (k : Nat) :
    run (stack (n+1) s) (date s k)=stack (n+1) (turns s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [date,add,ih,sweep,turns]

def empty (q : Queue) := ∃k,(run q k).data=[]

theorem stays {s : Queue} {k : Nat} (h : (run s k).data=[]) (i : Nat) :
    (run s (k+i)).data=[] := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Nat.add_succ,run,tick,ih];exact ih

theorem correct (n : Nat) (s : State) : empty (stack (n+1) s) ↔ drains s := by
  constructor
  · rintro ⟨k,h⟩
    apply Classical.byContradiction
    intro g
    have bound (i : Nat) : i≤date s i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have pos := List.length_pos_iff.mpr (show (turns s i).ones≠[] from fun z => g ⟨i,z⟩)
        rw [date];omega
    have t := stays h (date s k-k)
    rw [Nat.add_sub_of_le (bound k),atDate,stack] at t
    exact g ⟨k,(List.append_eq_nil_iff.mp t).1⟩
  rintro ⟨k,h⟩
  refine ⟨date s k,?_⟩
  rw [atDate,←show State.mk (turns s k).write [] = turns s k by rw [←h]]
  exact none _ _

theorem binary (n : Nat) (w : Word) :
    empty (stack (n+1) (scan 0 w)) ↔ ∃t,line source w t=[] := by
  rw [correct,halt]

def install (s : State) := load (steer 1 s.write s.ones)

theorem launch (n : Nat) (s : State) :
    empty (stack (n+1) s) ↔ ∃t,line source (install s) t=[] := by
  rw [correct,halt,Depth.drop (scan 0 (install s)) 2,install,transduction,chosen]

end Rule30.ForwardLoom.Bobbin.Fifo.Cascade
