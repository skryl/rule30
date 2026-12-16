import Rule30.CopperGuardHarborPortWindow

/-! Equivalence for a fixed, always-enabled test and a restarting
inspection of six actual bits, with unrestricted eastern continuation.
Failure to find a first asserted word leaves an infinite sequence of
physical returns. -/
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


theorem least (f : Nat → Prop) (h : ∃k,¬f k) : ∃k,(∀j<k,f j) ∧ ¬f k := by
  obtain ⟨k,l⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases v : ∀j<k,f j
    · exact ⟨k,v,l⟩
    apply Classical.byContradiction
    intro u
    apply v
    intro j r
    exact Classical.byContradiction fun w => u (ih j r w)

theorem Ready.unbroken (h : Ready x) (p : ∀k,hold (trial x k)) :
    Quiet x ∧ ∀k,Ready (trial x k) := by
  have w (k : Nat) : Passes x k := fun j _ => p j
  exact ⟨fun t => absent (fun i _ => (w (i+1)).read h (by omega)),
    fun k => (w k).restored h⟩

theorem Ready.quiet (h : Ready x) (e : x 48=false) :
    Quiet x ↔ ∀k,hold (trial x k) := by
  refine ⟨?_,fun p => (h.unbroken p).1⟩
  intro s k
  apply Classical.byContradiction
  intro w
  obtain ⟨j,q⟩ := least (fun i => hold (trial x i)) ⟨k,w⟩
  exact s _ ((show Fault x j from q).first h e).1

theorem Ready.report (h : Ready x) (e : x 48=false) :
    (∃t,mark x t) ↔ ∃k,data (trial x k) ∉ [2,6,10,26,38,42,58] := by
  simp only [←continueIff]
  constructor
  · rintro ⟨t,v⟩
    apply Classical.byContradiction
    intro u
    exact (h.unbroken (fun k => Classical.byContradiction (fun w => u ⟨k,w⟩))).1 _ v
  intro s
  obtain ⟨j,q⟩ := least (fun i => hold (trial x i)) s
  exact ⟨_,((show Fault x j from q).first h e).1⟩

theorem Ready.exact (h : Ready x) (e : x 48=false) :
    first x t ↔ ∃k,Fault x k ∧ t=date x k := by
  constructor
  · intro u
    have s := (h.report e).mp ⟨_,u.1⟩
    simp only [←continueIff] at s
    obtain ⟨j,q⟩ := least (fun i => hold (trial x i)) s
    have v := (show Fault x j from q).first h e
    have r := Nat.le_of_not_gt fun g => u.2 _ g v.1
    have l := Nat.le_of_not_gt fun g => v.2 _ g u.1
    exact ⟨j,q,by omega⟩
  rintro ⟨j,q,rfl⟩
  exact q.first h e

theorem interference (h : Ready x) (v : hold x) (w : Ready y) (e : y 48=true) :
    Ready (run x 20) ∧ step y 47≠step x 47 := by
  have u : lag (data y)=1 := by
    have q : (data y).testBit 0=true := by
      rwa [data,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero]
    exact (show ∀z : Fin 64,z.val.testBit 0=true → lag z.val=1 by decide +kernel)
      ⟨data y,short _ 48 6⟩ q
  have b := w.lose (by unfold hold;omega)
  rw [u] at b
  have a := (h.before (t:=1) (by decide) (by unfold hold at v;omega)
    1 (by decide)).read (by decide)
  exact ⟨h.back v,fun r => b (r.trans a)⟩


end Port

end Rule30.Copper.GuardHarbor
