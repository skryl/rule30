import Rule30.CouplerStripeSelectBankVoteEastRelayResult

/-! One fixed geometric sequence of selected ticks. The
factor five contributes time while preserving the marker of the
much earlier power-of-four clock. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def tick (s r : Nat) := s*20^r
def slow (s r : Nat) := s*4^r

structure Pick (x : Row) (s r : Nat) (p : Point) : Prop where
  ready : Bridge.Ready x p
  time : p.tick=tick s r

variable {x : Row} {j s r : Nat} {p q : Point}

theorem step (s r : Nat) : tick s (r+1)=tick s r*20 := by
  rw [tick,tick,Nat.pow_succ,Nat.mul_assoc]

theorem ordered (s : Nat) {a b : Nat} (l : a≤b) : tick s a≤tick s b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)

theorem small (s : Nat) {a b : Nat} (l : a≤b) : slow s a≤slow s b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)

theorem choose (h : Seed x j) (c : Clock x s) (r : Nat) : ∃p,Pick x s r p := by
  obtain ⟨p,e,a⟩ := Bridge.existsPoint h (multiple c (20^r) (Nat.pow_pos (by decide)))
  exact ⟨p,a,e⟩

theorem unique (a : Pick x s r p) (b : Pick x s r q) : p=q :=
  Route.fixed a.ready b.ready (a.time.trans b.time.symm)

theorem factor (r : Nat) : ∃n,5^r=2*n+1 := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨5*n+2,by rw [Nat.pow_succ,e];omega⟩

theorem short (h : Seed x j) (c : Clock x s) (a : Pick x s r p) :
    Visit x (slow s r) p.slot p.side := by
  obtain ⟨k,b,g⟩ := visit h (multiple c (4^r) (Nat.pow_pos (by decide)))
  obtain ⟨n,e⟩ := factor r
  have z := odd h g n
  have u : Visit x p.tick p.slot p.side := a.ready
  rw [a.time,tick,show (20:Nat)=4*5 by decide,Nat.mul_pow,e,←Nat.mul_assoc] at u
  obtain ⟨a,b⟩ := East.fixed h u z
  rw [a,b]
  exact g

theorem size (h : Seed x j) (c : Clock x s) (a : Pick x s r p) :
    p.slot+11≤slow s r := budget h (short h c a)

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
