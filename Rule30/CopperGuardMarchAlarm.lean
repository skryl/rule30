import Rule30.CopperGuardMarchSchedule

/-!
The all-time report is a fixed spatial 01. Each input supplies
an ordinary unedited orbit. A separate single-cell intervention
at their common command swaps their entire subsequent histories.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal.Repetition (Failed)
open CopperGuard.Two (hitAt)
open Watched (alarm)

variable (n : Nat)

theorem early : tick n<due n := by unfold due;omega

theorem firstReport : Watched.Control.First (start n false) (due n) := by
  obtain ⟨p,l⟩ := mounted n false
  have g := (Copper.announce p (Copper.clean p.1 (reserved n)) l).1
  exact ⟨(hitAt ..).mpr g.1,fun i h e => g.2 i h ((hitAt ..).mp e)⟩

theorem never (t : Nat) : ¬alarm.fires (run (start n true) t) := by
  obtain ⟨p,l⟩ := mounted n true
  intro h
  have e := (hitAt _ _ _).mp h
  by_cases u : t<tick n
  · obtain ⟨_,_,_,a⟩ := Copper.clean p.1 (reserved n)
    exact a t u e
  rw [show t=tick n+(t-tick n) by omega,run_add] at e
  exact (p.block l).1 _ _ e

theorem broken (b : Bool) : Failed (run (start n b)) 0 ↔ b=false := by
  obtain ⟨p,l⟩ := mounted n b
  rw [start,Copper.centered,station,Copper.inTime p (Copper.clean p.1 (reserved n))]
  exact iff_of_eq (congrArg (·=false) l)

theorem single (b : Bool) :
    Copper.flip (run (start n b) (tick n)) (origin n)=run (start n (!b)) (tick n) := by
  funext i
  rw [Copper.flip]
  split
  · rename_i e
    rw [e,capture,capture]
  rename_i h
  rw [start,start,Copper.translate,Copper.translate]
  have e := cross n (station n+i) (by unfold origin at h;omega)
  cases b
  · exact e.symm
  exact e

def edited (n : Nat) (b : Bool) (t : Nat) :=
  if t<tick n then run (start n b) t else
    run (Copper.flip (run (start n b) (tick n)) (origin n)) (t-tick n)

theorem changed (b : Bool) (t : Nat) (a : tick n≤t) :
    edited n b t=run (start n (!b)) t := by
  rw [edited,if_neg (by omega),single,←run_add,Nat.add_sub_of_le a]

theorem veto (t : Nat) : ¬alarm.fires (edited n false t) := by
  by_cases e : tick n≤t
  · rw [changed n _ _ e];exact never n t
  rw [edited,if_pos (by omega)]
  exact (firstReport n).2 _ (by have := early n;omega)

theorem ignite :
    alarm.fires (edited n true (due n)) ∧ ∀ t<due n, ¬alarm.fires (edited n true t) := by
  constructor
  · rw [changed n _ _ (Nat.le_of_lt (early n))]
    exact (firstReport n).1
  intro t l
  by_cases e : tick n≤t
  · rw [changed n _ _ e];exact (firstReport n).2 t l
  rw [edited,if_pos (by omega)]
  exact never n t

end Rule30.Copper.GuardMarch
