import Rule30.CouplerStripeRiseStopWait
import Rule30.CouplerStripeRiseStopChase

/-! Two raw bits at the record token and the previously defined
local flag suffice for an exact alarm for bounded marker depth.
If the alarm fires once then it fires arbitrarily late. The
observer never changes a Rule 30 cell. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s k : Nat} {a : Bool}

theorem complete (p : Pivot.Enabled x) (h : ¬Wide x) :
    ∃s k a,Track.Follow x s k a ∧ Last x (spot k a) ∧
      (∀t,¬Track.Meets x k a t) ∧
      ∀u,∃t,u<t ∧ Waiting x s k a t ∧ Tie x k a t := by
  obtain ⟨i,d⟩ := deepest p h
  obtain ⟨w,j,b,y,rfl⟩ := earliest p d
  obtain ⟨c,l,g⟩ := actual p y
  have f := quiet p d (by omega)
  refine ⟨w,j,b,y,d,f,?_⟩
  intro u
  obtain ⟨n,e,rfl⟩ := (Track.exactClock p _).mp c
  obtain ⟨m,h,z,a⟩ := again p (s:=n) g u
  have q : Track.Clock x (tick m) := (Track.exactClock p _).mpr ⟨m,by omega,rfl⟩
  refine ⟨tick m+j,by unfold tick;omega,⟨y,?_,fun t _ _ => f t⟩,?_⟩
  · unfold Track.index tick
    omega
  exact (tie p q (by omega)).mpr a

theorem exactAlarm (p : Pivot.Enabled x) :
    (∃t,Report x t) ↔ ¬Wide x := by
  constructor
  · rintro ⟨_,_,_,_,w,y⟩
    exact (sound p w y).finite p
  intro h
  obtain ⟨s,k,a,_,_,_,u⟩ := complete p h
  obtain ⟨t,_,w,y⟩ := u 0
  exact ⟨t,s,k,a,w,y⟩

theorem quietIff (p : Pivot.Enabled x) :
    (∀t,¬Report x t) ↔ Wide x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    obtain ⟨t,y⟩ := (exactAlarm p).mpr g
    exact h t y
  exact fun h t y => (exactAlarm p).mp ⟨t,y⟩ h

theorem noFalsePositive (n t : Nat) :
    ¬Report (frame (Depth.base true) n) t :=
  (quietIff (shifted Pivot.original n)).mpr (advanced n) t

theorem unboundedSilence (p : Pivot.Enabled x) (u : ∀t,¬Report x t) (A : Test) :
    Fired A x ↔ Fired A (Depth.base true) :=
  sameAlarms p Pivot.original ((quietIff p).mp u) seedWide A

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
