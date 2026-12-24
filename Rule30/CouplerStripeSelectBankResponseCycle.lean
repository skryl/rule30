import Rule30.CouplerStripeSelectBankResponsePosition
import Rule30.CouplerStripeSelectBankResponseReturn

/-! If the first outgoing command is a toggle, the first
restoration with the new value takes one half-period. A hold needs
two. No earlier positive return satisfies the same observation. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

def delay (p : Nat) (a : Bool) := if a then p else p+p

def Match (x : Row) (j t d : Nat) (y : Bool) :=
  Restored x j t d ∧ ray x (t+d) j=y

def First (x : Row) (j t d : Nat) (y : Bool) :=
  0<d ∧ Match x j t d y ∧ ∀e,0<e → Match x j t e y → d≤e

structure Step (x : Row) (j p t v : Nat) (a : Bool) : Prop where
  fresh : Relay.Emits x j t (t+v) (ray x t j ^^ a)
  byReturn : v≤delay p a
  renewed : First x j t (delay p a) (ray x t j ^^ a)

variable {x : Row} {s j t p v : Nat} {a : Bool}

theorem two (h : Live x s j p) (l : s≤t) : Match x j t (p+p) (ray x t j) := by
  rw [Match,Restored,←Nat.add_assoc,h.active.flips _ (by omega),h.active.flips _ l,Bool.not_not]
  exact ⟨fun i b => (h.west _ (by omega) i b).trans (h.west _ l i b),rfl⟩

theorem returnsAt (h : Live x s j p) (l : s≤t) :
    Match x j t (delay p a) (ray x t j ^^ a) := by
  cases a with
  | false => rw [Bool.xor_false]; exact two h l
  | true => rw [Bool.xor_true]; exact ⟨h.west _ l,h.active.flips _ l⟩

theorem earliest (h : Live x s j p) (r : Exact x j p) (l : s≤t) :
    First x j t (delay p a) (ray x t j ^^ a) := by
  have y := h.positive
  refine ⟨by unfold delay;split <;> omega,returnsAt h l,?_⟩
  intro d b g
  have c := r _ _ g.1
  have e := Nat.le_of_dvd b c
  cases a with
  | true => exact e
  | false =>
    have k : d≠p := by
      intro z
      have f := g.2
      rw [z,h.active.flips _ l,Bool.xor_false] at f
      exact (show ∀x : Bool,(!x)≠x by decide) _ f
    obtain ⟨m,u⟩ := c
    have a : 2≤m := by
      by_cases b : m≤1
      · rcases (show m=0 ∨ m=1 by omega) with w|w <;> rw [w] at u <;> omega
      omega
    have v := Nat.mul_le_mul_left p a
    change p+p≤d
    omega

theorem step (h : Live x s j p) (r : Exact x j p) (l : s≤t)
    (b : v≤p) (g : Trial x j p t v a) : Step x j p t v a :=
  ⟨g.pulse,by unfold delay;split <;> omega,earliest h r l⟩

end Rule30.WriteChain.Select.Bank.Response
