import Rule30.CouplerStripeRiseSeekGuard

/-! One fixed passive procedure recognizes a signed conjunction
at an unknown depth. The phase is sensed from the input. Its
two launch dates at each scale are independent of the data. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m n e r : Nat} {i j : Int} {u z : Bool} {data : Row}

theorem bare (h : Setup m i e) (l : 0<m) (u z : Bool) (n : Nat) :
    Report (load i e u z false) n ↔ n=m ∧ u=true ∧ z=false := by
  have p := pins i e u z false
  have g := edge h u z false
  cases u with
  | true => simp only [high p h l g n,true_and]
  | false =>
    cases z with
    | true => exact iff_of_false (middle p h g n) (by simp)
    | false =>
      rw [Report,align p h,alone h]
      have f := h.phase
      rw [row,←Switch.Register.add,show e+wait e=tick 1 by unfold wait tick;omega]
      exact iff_of_false (blank n) (by simp)

theorem guarded (h : Setup m i e) (l : 0<m) (v : j<i-1) (q : Hole r j)
    (u z : Bool) (f : Finite data) (n : Nat) :
    Report (mount i j e u z data) n ↔ n=m ∧ u=true ∧ z=false := by
  have p := mounted v e u z data
  have g := finite i j e u z f
  cases u with
  | true => simp only [high p h l g n,true_and]
  | false =>
    cases z with
    | true => exact iff_of_false (middle p h g n) (by simp)
    | false =>
      have a := h.rank.depth
      have d := difference h.phase (by omega) (empty h v data)
      rw [Report,align p h]
      exact iff_of_false (silence (ready p h g) d q.missing n) (by simp)

theorem seek (d : Nat) :
    ∃m i e r j,d<m ∧ m≤d+2 ∧ ↑d< -i ∧ Setup m i e ∧
      m<r ∧ r≤m+2 ∧ j<i-1 ∧ Hole r j ∧
      (∀u z n,Report (load i e u z false) n ↔ n=m ∧ u=true ∧ z=false) ∧
      ∀(data : Row), Finite data → ∀u z,
        (∀k,k<j → mount i j e u z data k=data k) ∧
        Operation (mount i j e u z data) m i e u z ∧
        (∀n,Report (mount i j e u z data) n ↔ n=m ∧ u=true ∧ z=false) := by
  obtain ⟨m,i,e,l,g,h⟩ := supply (d+1)
  obtain ⟨r,k,a,p,w,q⟩ := supply (m+1)
  have y := h.rank.depth
  have z := h.rank.farther q.rank (by omega)
  have v : k-1<i-1 := by omega
  refine ⟨m,i,e,r,k-1,by omega,by omega,by omega,h,by omega,by omega,v,q.gap,
    bare h (by omega),?_⟩
  intro data f u b
  exact ⟨fun j t => by rw [mount,if_neg (by omega),if_neg (by omega)],
    operation (mounted v e u b data) h (by omega) (finite _ _ _ _ _ f),
    guarded h (by omega) v q.gap u b f⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
