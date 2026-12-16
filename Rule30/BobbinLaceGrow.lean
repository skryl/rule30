import Rule30.BobbinLaceEqual
import Rule30.ForwardLoomBobbinGrow

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option Elab.async false

/-! The ordered mismatches become a growing FIFO. Per 3 generations
each false/true mismatch adds 5 high positions. True/false mismatches
retain five high positions. -/
variable (u : Pairs)

def strip : Letter → Word
  | (true,false) => List.replicate 5 false
  | (false,true) => [false,true,false,true,false,true,false,true,false,true]
  | _ => []

theorem order : u.flatMap later=lanes (u.flatMap strip) 0 2 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,lanes,List.flatMap_append,ih]
    obtain ⟨a,b⟩ := x
    cases a <;> cases b <;> rfl

theorem growing (m : Nat) :
    read (start u) (stamp (start u) (3+3*m))=⟨4,lanes (u.flatMap strip) m 2⟩ := by
  rw [exact,turns.add,residues,order,←ready]
  exact stages _ _

theorem weight :
    (u.flatMap strip).length = 5*u.count (true,false)+10*u.count (false,true) ∧
    (u.flatMap strip).count true=5*u.count (false,true) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.count_append,ih.1,ih.2]
    obtain ⟨a,b⟩ := x
    cases a <;> cases b <;>
      simp [strip,List.count_cons,List.replicate_succ] <;> omega

theorem gain (m : Nat) :
    (read (start u) (stamp (start u) (3+3*m))).ones.length=
      5*u.count (true,false)+10*u.count (false,true)+m*(5*u.count (false,true)) := by
  have h := Fifo.size (u.flatMap strip) m
  rw [growth,(weight u).1,(weight u).2] at h
  rw [growing]; exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Lace
