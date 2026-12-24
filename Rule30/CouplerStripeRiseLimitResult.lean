import Rule30.CouplerStripeRiseLimitTrain
import Rule30.CouplerStripeRiseLimitSwitch

/-! Changing only one bit arbitrarily far west can choose between
permanent silence and a provably late first report. The same first
report survives arbitrary additional finite edits farther west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {i : Int} {m : Nat}

theorem Hole.begins (h : Hole m i) (p : Pivot.Enabled x) (d : First x i) :
    Begins x i (2^(m+1)) := by
  have l : 0<2^(m+1) := Nat.pow_pos (by decide)
  exact ⟨h.locks p d,l,(h.exact p d l).mpr (Nat.dvd_refl _),
    fun _ b z => Nat.le_of_dvd b ((h.exact p d b).mp z)⟩

def date (m : Nat) (i : Int) := tick (2^(m+2))+flight i

theorem Hole.alarm (h : Hole m i) (p : Pivot.Enabled x) (d : First x i) :
    Train x (2^(m+1)) (m+1) i ∧ FirstAlarm x (date m i) := by
  have t := train p (h.begins p d) h.stride
  refine ⟨t,?_⟩
  rw [date,Nat.pow_succ,Nat.mul_two]
  exact t.first

theorem later (m : Nat) (i : Int) : m<date m i := by
  have u : m+2<2^(m+2) := Nat.lt_two_pow_self
  unfold date tick
  omega

theorem arbitrarilyLate (b : Nat) :
    ∃m i,b≤m ∧ ↑b< -i ∧ Hole m i ∧ Pivot.Enabled (raise i) ∧
      (∀j,j≠i → raise i j=Depth.base true j) ∧
      raise i i≠Depth.base true i ∧ b<date m i ∧
      FirstAlarm (raise i) (date m i) ∧ (∀t,¬Report (Depth.base true) t) ∧
      (∀x,Pivot.Enabled x → First x i → FirstAlarm x (date m i)) := by
  obtain ⟨j,k⟩ := rank b
  have step : ∃m i,b≤m ∧ Hole m i := by
    rcases nearby k with h|h
    · exact ⟨_,_,by omega,h⟩
    exact ⟨_,_,by omega,h⟩
  obtain ⟨m,i,u,h⟩ := step
  have z := h.bound
  obtain ⟨p,d⟩ := h.input
  refine ⟨m,i,u,by omega,h,p,fun j e => by rw [raise,if_neg e],?_,
    by have := later m i;omega,(h.alarm p d).2,
    (quietIff Pivot.original).mpr seedWide,fun _ px y => (h.alarm px y).2⟩
  rw [d.bit,Depth.origin _ _ d.neg]
  decide

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
