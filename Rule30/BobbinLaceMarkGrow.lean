import Rule30.BobbinLaceMarkCost

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! All disagreements produce permanent ordered high pairs.
The same fourth turn gives their number and all later growth. -/

def stream (u : Pairs) := u.flatMap (fun x =>
  if changed x then [false,true,false,true,false,true,false,true,false,true] else [])

variable (u : Pairs)

theorem two : turns (scan 0 (input u)) 2=⟨4,target u⟩ := by
  rw [input,transduction,transduced]

theorem three : turns (scan 0 (input u)) 3=⟨4,generated u⟩ := by
  rw [turns,two];exact turn2 u

theorem four : turns (scan 0 (input u)) 4=⟨4,survivors u⟩ := by
  rw [turns,three];exact turn3 u

theorem surviving :
    survivors u=lanes (stream u) 0 2 ∧
    (stream u).length=10*errors u ∧ (stream u).count true=5*errors u := by
  induction u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x u ih =>
    have h : stream (x::u)=(if changed x then [false,true,false,true,false,true,
        false,true,false,true] else []) ++ stream u := by rw [stream,List.flatMap_cons];rfl
    rw [survivors,List.flatMap_cons,←survivors,ih.1,
        h,List.length_append,List.count_append,
        ih.2.1,ih.2.2,lanes,lanes,List.flatMap_append,fourths,errors]
    cases p : changed x <;> refine ⟨rfl,?_⟩ <;>
      simp [List.count_cons] <;> omega

theorem after (m : Nat) :
    turns (scan 0 (input u)) (4+3*m)=⟨4,lanes (stream u) m 2⟩ := by
  rw [turns.add,four,(surviving u).1,←ready]
  exact stages _ _

theorem rising (m : Nat) :
    (read (input u) (stamp (input u) (4+3*m))).ones.length=
      10*errors u + m*(5*errors u) := by
  have h := Fifo.size (stream u) m
  rw [growth,(surviving u).2.1,(surviving u).2.2] at h
  rw [exact,after];exact h

theorem empty : (∃t,line source (input u) t=[]) ↔ same u := by
  rw [halt,Depth.drop _ 4,four,(surviving u).1,←ready,←halt]
  constructor
  · rintro ⟨t,h⟩
    have l := (surviving u).2.1
    by_cases e : stream u=[]
    · rw [e,List.length_nil] at l
      exact (bound u).2.mp (by omega)
    exact (immortal e t h).elim
  intro h
  have e : stream u=[] := List.length_eq_zero_iff.mp (by
    rw [(surviving u).2.1,(bound u).2.mpr h])
  rw [halt,ready,e]
  exact ⟨0,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
