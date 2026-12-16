import Rule30.BobbinLaceTime

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option Elab.async false

/-! Exact full exhaustion date. Only input letter counts enter the
candidate. The surviving case has no such date. -/
variable (u : Pairs)

theorem tallyEqual (h : same u) : (children (u.flatMap original)).length=tally u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [same,List.map_cons,List.map_cons,List.cons.injEq] at h
    obtain ⟨e,g⟩ := h
    change a=b at e
    subst b
    rw [List.flatMap_cons,children,List.flatMap_append,List.length_append,←children,←children,
      ih g,increment]
    cases a <;> rfl

theorem rawThird :
    line source (start u) (stamp (start u) 3)=children (u.flatMap original) := by
  rw [stamp,produced,exact,start,transduction,firstPasses]

theorem haltedAt (t : Nat) :
    line source (start u) t=[] ↔ same u ∧ last u≤t := by
  by_cases m : same u
  · have e : (read (start u) (stamp (start u) 3)).ones=[] := by
      rw [exact,residues]
      exact (matched u).mpr m
    rw [and_iff_right m]
    by_cases b : stamp (start u) 3≤t
    · have g := finish e (t-stamp (start u) 3)
      rw [Nat.add_sub_of_le b,rawThird,tallyEqual u m] at g
      rw [g,last]
      rw [turnTime,secondEnd] at *
      omega
    refine iff_of_false (notEarlier u _ (by omega)) ?_
    rw [turnTime,secondEnd] at b
    unfold last
    omega
  exact iff_of_false (never u m t) (fun h => m h.1)

end Rule30.ForwardLoom.Bobbin.Fifo.Lace
