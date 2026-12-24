import Rule30.CouplerStripeSelectBankVoteBounceMirror

/-! At the first physical clock match the observer
starts the shuttle. Each return to the clock admits one more
flag, conditional on the actual word there. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

inductive Emit (x : Row) : Nat → Prop
  | initial {s : Nat} (mark : Track.Clock x s)
      (first : ∀u : Nat,u<s → ¬Track.Clock x u) : Emit x s
  | next {s t : Nat} (previous : Emit x s)
      (trip : RoundTrip s t) (mark : Track.Clock x t) : Emit x t

variable {x : Row} {s t m j : Nat}

theorem clock (g : Emit x s) : Track.Clock x s := by
  cases g with
  | initial c _ => exact c
  | next _ _ c => exact c

theorem start (h : Pivot.Enabled x) : Emit x (Rise.pulse 0) :=
  .initial (Track.atTime h _) (fun _ l c => Nat.not_lt_of_le (Track.first h c) l)

theorem turn (m : Nat) (t : Nat) :
    RoundTrip (Rise.pulse m) t ↔ t=Rise.pulse (m+1) := by
  rw [cycle (Track.positive m) (by rw [Track.pulseEq,Track.index];omega),Rise.twice]

theorem exactLaunch (h : Pivot.Enabled x) (t : Nat) :
    Emit x t ↔ ∃m,t=Rise.pulse m := by
  constructor
  · intro g
    induction g with
    | @initial s c v =>
      have p := Track.first h c
      have q : ¬Rise.pulse 0<s := fun l => v _ l (Track.atTime h 0)
      exact ⟨0,by omega⟩
    | next _ y _ ih =>
      obtain ⟨m,rfl⟩ := ih
      exact ⟨m+1,(turn m _).mp y⟩
  rintro ⟨m,rfl⟩
  induction m with
  | zero => exact start h
  | succ m ih => exact .next ih ((turn m _).mpr rfl) (Track.atTime h _)

theorem increasing (l : m≤j) : Rise.pulse m≤Rise.pulse j := by
  rw [Track.pulseEq,Track.pulseEq,Track.index,Track.index]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)

theorem doubled (h : Pivot.Enabled x) (f : Emit x s) (g : Emit x t) (u : s<t) :
    s+s≤t := by
  obtain ⟨m,rfl⟩ := (exactLaunch h _).mp f
  obtain ⟨j,rfl⟩ := (exactLaunch h _).mp g
  have p : m+1≤j := by
    by_cases l : j≤m
    · have := increasing l;omega
    omega
  rw [←Rise.twice]
  exact increasing p

end Rule30.WriteChain.Select.Bank.Vote.Bounce
