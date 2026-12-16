import Rule30.CopperGuardHarborBayRun

/-! An unscheduled stop, read from site 1. No gate samples
or observer state are needed beyond the previous detector bit. -/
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
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

theorem firstStop (e : result x k=none) : ∃j,Stops x j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases v : Runs x k
    · exact ⟨k,v,e⟩
    apply Classical.byContradiction
    intro u
    exact v (fun j l w => u (ih j l w))

theorem Ready.quiet (h : Ready x) : Quiet x ↔ ∀k,result x k≠none := by
  constructor
  · intro v k e
    obtain ⟨j,q⟩ := firstStop e
    exact v _ (q.first h).1
  intro p
  apply h.boot.quiet.mpr
  intro k
  have q : Runs x k := fun j _ => p j
  exact q.misses h k (by omega)

theorem Ready.eventual (h : Ready x) :
    (∃t,Pair x 1 t) ↔ ∃k,Stops x k := by
  constructor
  · rintro ⟨t,e⟩
    apply Classical.byContradiction
    intro v
    exact (h.quiet.mpr fun _ r => v (firstStop r)) t e
  rintro ⟨k,q⟩
  exact ⟨_,(q.first h).1⟩

theorem Ready.time (h : Ready x) :
    FirstPair x 1 t ↔ ∃k,Stops x k ∧ t=10*k+26 := by
  constructor
  · intro p
    obtain ⟨k,q⟩ := h.eventual.mp ⟨_,p.1⟩
    have w := q.first h
    have a := Nat.le_of_not_gt fun e => p.2 _ e w.1
    have l := Nat.le_of_not_gt fun e => w.2 _ e p.1
    exact ⟨k,q,by omega⟩
  rintro ⟨k,q,rfl⟩
  exact q.first h

theorem Ready.up (h : Ready x) : x 9=true := by
  have e := word_bit x 1 (show 8<9 by decide)
  rw [h.2] at e
  exact e.symm

theorem Stopped.down (h : Stopped x) : x 9=false := by
  have e := word_bit x 1 (show 8<10 by decide)
  rw [h.2] at e
  exact e.symm

theorem Ready.flag (h : Ready x) :
    Quiet x ↔ ∀k,sample x k 9=true := by
  rw [h.quiet]
  constructor
  · intro e k
    exact (Runs.ready (k:=k) (fun j _ => e j) h).up
  intro p k e
  obtain ⟨j,q⟩ := firstStop e
  have m := (q.stopped h).down
  rw [p] at m
  contradiction

theorem Ready.restore (h : Ready x) (q : Quiet x) (k : Nat) :
    Ready (sample x k) ∧ result x k=some (sample x (k+1) 10) := by
  have p (i : Nat) : Runs x i := fun j _ => h.quiet.mp q j
  exact ⟨(p k).ready h,((p k).survives h).mpr ⟨(p _).ready h,rfl⟩⟩

end Bay

end Rule30.Copper.GuardHarbor
