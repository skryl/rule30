import Rule30.CouplerArchiveScreen

/-! The eight code words pass no branch of the backward check. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

set_option maxHeartbeats 30000000 in
theorem rejection : ∀a b c : Bool,reject (pulse a b c) 60 0=true := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem excluded (e : Trace x i (pulse a b c)) (g : Western x i) : False := by
  have r := accepted e (k:=60) (u:=0) (by decide) (fun t h=>by omega) g
  rw [rejection] at r
  exact Bool.noConfusion r

end Rule30.Coupler.Archive.Pickup
