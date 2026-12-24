import Rule30.CouplerStripeRiseStopSignal
import Rule30.CouplerStripeSelectBankVoteTrackDecision

/-! On any permitted row each ride of the record token ends at
the address of a real visit. If a later visit lies deeper, a first
strict contact exists by that later launch plus the contact delay. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s t u k j : Nat} {a b : Bool}

theorem clocked (y : Track.Next x u k a s) : Track.Clock x s := by
  obtain ⟨v,h,g⟩ := Track.source y.reached
  rw [show s=v by omega]
  exact g.1

theorem real (p : Pivot.Enabled x) (l : 0<k)
    (y : Track.Next x u k a s) (w : Track.Trip x s k j b) :
    8≤j ∧ Flow.Link x s j true b := by
  obtain ⟨i,d,g,h⟩ := Track.issue p (clocked y)
  obtain ⟨rfl,rfl⟩ := Track.unique w (Track.ride h.scan l (Track.order p y h.scan))
  exact ⟨g,h⟩

theorem actual (p : Pivot.Enabled x) (z : Track.Follow x s k a) :
    Track.Clock x s ∧ 8≤k ∧ Visit x s (spot k a) := by
  induction z with
  | initial y w =>
    obtain ⟨l,g⟩ := real p (by decide) y w
    exact ⟨clocked y,l,_,_,l,g,rfl⟩
  | next _ y w ih =>
    obtain ⟨l,g⟩ := real p (by have := ih.2.1;omega) y w
    exact ⟨clocked y,l,_,_,l,g,rfl⟩

theorem start (p : Pivot.Enabled x) :
    ∃k a,Track.Follow x (Rise.pulse 0) k a := by
  obtain ⟨k,a,l,g⟩ := Rise.atPulse p 0
  exact ⟨k,a,.initial (Track.begins p) (Track.ride g.scan (by decide) (by omega))⟩

theorem firstContact (e : s<t) (h : Track.Meets x k a (t+k)) :
    ∃u,u≤t ∧ Track.Next x (s+k) k a u := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases y : ∃v,s+k<v ∧ v<t+k ∧ Track.Meets x k a v
    · obtain ⟨v,b,l,g⟩ := y
      obtain ⟨u,rfl,_⟩ := Track.source g
      obtain ⟨f,w,z⟩ := ih u (by omega) (by omega) g
      exact ⟨f,by omega,z⟩
    exact ⟨t,by omega,by omega,h,fun v b l g => y ⟨v,b,l,g⟩⟩

theorem advance (p : Pivot.Enabled x) (z : Track.Follow x s k a)
    (y : Track.Next x (s+k) k a t) : ∃j b,Track.Follow x t j b := by
  obtain ⟨j,b,_,g⟩ := Track.issue p (clocked y)
  have l := (actual p z).2.1
  exact ⟨j,b,.next z y (Track.ride g.scan (by omega) (Track.order p y g.scan))⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
