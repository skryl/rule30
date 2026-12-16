import Rule30.BobbinLaceMarkReserve

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! First empty date, proved by the final zero sweep.
No past prefix can be empty because emptiness is absorbing. -/

def endAt (n : Nat) := 1340*n+464

variable (u : Pairs)

theorem fourthLength :
    (line source (input u) (stamp (input u) 4)).length=20*u.length+15*errors u+5 := by
  rw [stamp,produced,exact,three]
  change (children (generated u)).length=_
  rw [generated,join,List.length_append,(block3 u).2]
  rfl

theorem lastSweep :
    stamp (input u) 4+20*errors u=1320*u.length+459 := by
  have h := (block2 u).2
  rw [stamp,launch,whole,tail2,join,join,List.length_append,List.length_append,
      List.length_append,pad3,silent,List.length_replicate,sweepAt,
      show (children lft).length=13 from rfl,
      show (children rgt).length=22 from rfl]
  omega

theorem exactEnd (t : Nat) :
    line source (input u) t=[] ↔ same u ∧ endAt u.length≤t := by
  by_cases h : same u
  · let s := stamp (input u) 4
    have b := lastSweep u
    have c := fourthLength u
    have d := (bound u).2.mpr h
    have e : (read (input u) s).ones=[] := by
      have l : stream u=[] := List.length_eq_zero_iff.mp (by rw [(surviving u).2.1,d])
      rw [show s=stamp (input u) 4 from rfl,exact,four]
      change survivors u=[]
      rw [(surviving u).1,l];rfl
    change s+_= _ at b
    change (line source (input u) s).length= _ at c
    unfold endAt
    by_cases g : s≤t
    · have f := Fifo.finish e (t-s)
      rw [Nat.add_sub_of_le g] at f
      rw [f]
      exact ⟨fun _ => ⟨h,by omega⟩,fun a => by omega⟩
    refine iff_of_false ?_ (fun a => by omega)
    intro z
    have f := Bobbin.blank _ _ (s-t) z
    rw [Nat.add_sub_of_le (by omega)] at f
    rw [f,List.length_nil] at c
    omega
  exact iff_of_false (fun z => h ((empty u).mp ⟨t,z⟩)) (fun z => h z.1)

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
