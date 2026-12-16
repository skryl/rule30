import Rule30.CouplerFlareCode

/-! A fixed, one-column readout. Arm on the first double zero,
then check two more bits for the flag or read four bits for the
whole word. No absolute time or tap position enters either test. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


def readyRow (f : Fault) := run (restart 0 f) (11*slot f)

variable (f : Fault)

theorem adjusted (t : Nat) :
    branch 0 f (date f+29+t)=run (readyRow f) (38+t) := by
  rw [suffix 0 f _ (by unfold date;omega),readyRow,←run_add,
    show date f+29+t-176=11*slot f+(38+t) by unfold date;omega]

theorem trigger (t : Nat) :
    detectsFirst (branch 0 f) t ↔ t=date f+29 := by
  have v : detectsFirst (branch 0 f) (date f+29) := detector 0 f
  constructor
  · intro h
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun b => h.2 _ b v.1))
      (Nat.le_of_not_gt (fun b => v.2 _ b h.1))
  rintro rfl
  exact v

theorem confirmed :
    confirms (branch 0 f) (date f+29) ↔ f=0 := by
  have e := tested f
  unfold verifies at e
  obtain ⟨z,p,a,h,_⟩ := Rounds.through (back 0 f) (progress 0 f 6 (by decide)) e
  rw [beq_iff_eq] at p
  rw [confirms,adjusted,adjusted]
  exact (checkPair a h).trans (by rw [p,decide_eq_true_eq])

theorem readBack :
    decode (branch 0 f) (date f+29)=f := by
  have e := allValues f
  unfold decodes at e
  obtain ⟨z,p,a,h,_⟩ := Rounds.through (back 0 f) (progress 0 f 6 (by decide)) e
  rw [beq_iff_eq] at p
  rw [decode,adjusted,adjusted,adjusted,adjusted]
  exact (convert a h).trans p

theorem selective :
    accepts (branch 0 f) ↔ values 0 (trial 0 f)=Siren.flag := by
  rw [←unique,timing]
  constructor
  · rintro ⟨t,h,v⟩
    rw [(trigger f t).mp h] at v
    exact (confirmed f).mp v
  intro h
  exact ⟨_,(trigger f _).mpr rfl,(confirmed f).mpr h⟩

def receives (y : Nat → Row) (w : Word) :=
  ∃ t,detectsFirst y t ∧ pattern (decode y t)=w

theorem recovery (w : Word) :
    receives (branch 0 f) w ↔ values 0 (trial 0 f)=w := by
  rw [replaced]
  constructor
  · rintro ⟨t,h,v⟩
    rwa [(trigger f t).mp h,readBack] at v
  intro p
  exact ⟨_,(trigger f _).mpr rfl,by rw [readBack,p]⟩

theorem control (w : Word) : ¬receives (run (board 0 false)) w := by
  rintro ⟨t,h,_⟩
  exact silent 0 ((Column.equivalence (ready 0 false)).mp ⟨t,h.1⟩)

theorem legitimate (b : Bool) :
    accepts (run ((code 0).row [b])) ↔ marked b := by
  rw [placed,mark]
  cases b
  · refine iff_of_false ?_ (by decide)
    rintro ⟨t,h,_⟩
    exact silent 0 ((Column.equivalence (ready 0 false)).mp ⟨t,h.1⟩)
  rw [←show branch 0 0=run (board 0 true) from funext (ordinary 0),selective,
    natural,actual]
  simp

end Rule30.Coupler.FlareMark
