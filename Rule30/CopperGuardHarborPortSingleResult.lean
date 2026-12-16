import Rule30.CopperGuardHarborPortSingleAlarm

/-! The single fixed word reports exactly when the repeating
gate first exits. Infinite gate success implies silence forever.
An accepted first operand suffices to arm the detector. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}

namespace Single

variable {b : Bool}


theorem quiet (h : Ready x) (l : Legal x) :
    Quiet x ↔ ∀j,hold (trial x j) := by
  constructor
  · intro q j
    apply Classical.byContradiction
    intro u
    obtain ⟨n,f⟩ := least (fun i => hold (trial x i)) ⟨j,u⟩
    exact q _ (earliest (show Fault x n from f) h l).1
  intro v t
  exact absent (fun i _ => along (k:=i+1) (fun j _ => v j) h (by omega))

theorem reports (h : Ready x) (l : Legal x) :
    (∃t,test x t) ↔ ∃j,data (trial x j) ∉ [2,6,10,26,38,42,58] := by
  simp only [←continueIff]
  constructor
  · rintro ⟨t,v⟩
    apply Classical.byContradiction
    intro u
    exact (quiet h l).mpr (fun j => Classical.byContradiction (fun f => u ⟨j,f⟩)) t v
  intro u
  obtain ⟨n,f⟩ := least (fun j => hold (trial x j)) u
  exact ⟨_,(earliest (show Fault x n from f) h l).1⟩

theorem exactTime (h : Ready x) (l : Legal x) :
    first x t ↔ ∃j,Fault x j ∧ t=date x j := by
  constructor
  · intro u
    have w := (reports h l).mp ⟨_,u.1⟩
    simp only [←continueIff] at w
    obtain ⟨j,f⟩ := least (fun n => hold (trial x n)) w
    have q := earliest (show Fault x j from f) h l
    have b := Nat.le_of_not_gt fun r => q.2 _ r u.1
    have c := Nat.le_of_not_gt fun r => u.2 _ r q.1
    exact ⟨j,f,by omega⟩
  rintro ⟨j,q,rfl⟩
  exact earliest q h l

theorem follow (h : Ready x) (u : Fault x k) (r : 0<k) (w : Port.first x t) :
    first x (20*k+(if t=20*k+8 then 20 else 8)) := by
  have m : hold x := u.1 0 r
  have l : Legal x := Or.inl m
  have y : x 48=false := by
    have e : ∀j : Fin 64,lag j.val=21 → j.val.testBit 0=false := by decide +kernel
    have z := e ⟨data x,short _ 48 6⟩ m
    simpa only [data,word_bit _ _ (by decide : 0<6),Int.natCast_zero,Int.add_zero] using z
  have s := u.first h y
  have a := Nat.le_of_not_gt fun e => s.2 _ e w.1
  have c := Nat.le_of_not_gt fun e => w.2 _ e s.1
  have q : t=20*k+lag (data (trial x k)) := by unfold Port.date at a c;omega
  have g : ∀j : Fin 64,fail j.val → finish (long j.val)=if lag j.val=8 then 20 else 8 := by
    unfold fail
    decide +kernel
  have e := g ⟨data (trial x k),short _ 48 6⟩ (u.next h l)
  have p := earliest u h l
  dsimp only at e
  rw [date,e] at p
  simp only [show t=20*k+8 ↔ lag (data (trial x k))=8 by omega]
  exact p


end Single

end Port

end Rule30.Copper.GuardHarbor
