import Rule30.CouplerStripeRiseLimitFirst
import Rule30.CouplerStripeRiseLimitPeriod

/-! Every bounded input has one arithmetic progression of
reports beginning at the second visit to its deepest marker.
The first visit is within the very first period. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Train (x : Row) (s n : Nat) (i : Int) :=
  ∀t,Report x t ↔ ∃v : Nat,t=tick (s+2^n*(v+1))+flight i

def FirstAlarm (x : Row) (t : Nat) :=
  Report x t ∧ ∀u,Report x u → t≤u

variable {x : Row} {i : Int} {s n : Nat}

theorem short (p : Pivot.Enabled x) (b : Begins x i s) (h : Threshold i n) :
    s≤2^n := by
  by_cases e : 2^n<s
  · obtain ⟨j,y⟩ := visit p (show 0<s-2^n by omega)
    obtain ⟨r,k⟩ := rank n
    have l := (h n r k).mpr (Nat.le_refl n)
    have u : s=s-2^n+unit n 0 := by simp [unit];omega
    have z := compare p y b.visit u k
    have f : j=i := by omega
    rw [f] at y
    have := b.first _ (by omega) y
    have g : 0<2^n := Nat.pow_pos (by decide)
    omega
  omega

theorem train (p : Pivot.Enabled x) (b : Begins x i s) (h : Threshold i n) :
    Train x s n i := by
  intro t
  rw [reading p b]
  constructor
  · rintro ⟨u,l,g,rfl⟩
    obtain ⟨v,e⟩ := (interval p b.visit h l).mp g
    cases v with
    | zero => rw [Nat.mul_zero] at e;omega
    | succ v => exact ⟨v,by rw [←e,Nat.add_sub_of_le (by omega)]⟩
  rintro ⟨v,rfl⟩
  have l : s<s+2^n*(v+1) := Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
  exact ⟨_,l,(interval p b.visit h l).mpr
    (by rw [Nat.add_sub_cancel_left];exact Nat.dvd_mul_right _ _),rfl⟩

theorem Train.first (e : Train x s n i) : FirstAlarm x (tick (s+2^n)+flight i) := by
  refine ⟨(e _).mpr ⟨0,by simp⟩,?_⟩
  intro u g
  obtain ⟨v,rfl⟩ := (e _).mp g
  rw [Nat.mul_succ]
  unfold tick
  omega

theorem timing (p : Pivot.Enabled x) (g : ¬Wide x) :
    ∃s n i,0<s ∧ s≤2^n ∧ Begins x i s ∧ Threshold i n ∧ Train x s n i := by
  obtain ⟨i,d⟩ := deepest p g
  obtain ⟨s,b⟩ := minimal d
  obtain ⟨n,h⟩ := threshold i
  exact ⟨s,n,i,b.pos,short p b h,b,h,train p b h⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay
