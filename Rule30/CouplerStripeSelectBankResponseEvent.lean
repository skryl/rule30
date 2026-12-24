import Rule30.CouplerStripeSelectBankDispatchResult

/-! Sample a receiver at any settled time. Take the first
actual emission strictly later. The change bit records whether
that emission reversed the sampled tap bit. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)

def next (x : Row) (j p t : Nat) := Cascade.seek x j t (p+1)

def out (x : Row) (j p t : Nat) := ray x (next x j p t) j

def changed (x : Row) (j p t : Nat) := ray x t j ^^ out x j p t

structure Live (x : Row) (s j p : Nat) : Prop where
  active : Source x s j p
  west : ∀u,s≤u → Carrier.Agree (↑j-1) (ray x (u+p)) (ray x u)
  positive : 0<p
  multiple : p%4=0

attribute [local irreducible] Carrier.ray

variable {x : Row} {s j t p : Nat}

theorem returns (h : Live x s j p) (l : s≤t) :
    Relay.Emits x j t (next x j p t) (out x j p t) ∧ next x j p t≤t+p+1 := by
  have g := h.active
  have e : p%2=0 := by have a := h.multiple;omega
  obtain ⟨v,b,c,w⟩ := found g l e
  have m := (Cascade.actual g (by omega : s≤v)).mpr w
  have a : Cascade.First x j t (next x j p t) :=
    Cascade.search ⟨v,b,by omega,m⟩
  refine ⟨⟨a.1,a.2.1,?_⟩,Nat.le_trans (a.2.2 _ b m) (by omega)⟩
  intro u y d f
  exact Nat.not_lt_of_ge (a.2.2 _ y ((Cascade.actual g (by omega)).mpr f)) d

theorem direct (h : Live x s j p) (l : s≤t) (a : Relay.mode x j t=true) :
    next x j p t=t+1 := by
  have m := (Cascade.actual h.active (by omega : s≤t+1)).mpr (Relay.marker.mp a)
  exact Cascade.unique (Cascade.emits (returns h l).1) ⟨by omega,m,fun _ b _ => b⟩

theorem later (h : Live x s j p) (l : s≤t) (a : Relay.mode x j t=false) :
    next x j p t=next x j p (t+1) := by
  have m := Cascade.emits (returns h l).1
  have k : next x j p t≠t+1 := by
    intro e
    have f := m.2.1
    rw [e] at f
    exact Bool.false_ne_true (a.symm.trans (Relay.marker.mpr (Cascade.pair f)))
  have v := m.1
  exact Cascade.unique ⟨by omega,m.2.1,fun _ b => m.2.2 _ (by omega)⟩
    (Cascade.emits (returns h (by omega)).1)

end Rule30.WriteChain.Select.Bank.Response
