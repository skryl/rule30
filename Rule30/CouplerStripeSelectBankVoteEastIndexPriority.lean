import Rule30.CouplerStripeSelectBankVoteEastStripResult

/-! The priority function scans a finite answer word for
its first disagreement with the reference. On complete equality
it returns the index immediately after the supplied word. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

def priority (w r : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := priority w r n
    if k<n then k else if w n=r n then n+1 else n

structure Winner (w r : Nat → Bool) (m k : Nat) : Prop where
  range : k≤m
  before : ∀i : Nat,i<k → w i=r i
  miss : k<m → w k≠r k

def Match (w r : Nat → Bool) (m : Nat) := ∀i : Nat,i<m → w i=r i

variable {w r : Nat → Bool} {m k i : Nat}

theorem winner (w r : Nat → Bool) (m : Nat) :
    Winner w r m (priority w r m) := by
  induction m with
  | zero => rw [priority];exact ⟨Nat.le_refl _,fun _ l => False.elim (by omega),fun l => False.elim (by omega)⟩
  | succ m ih =>
    have l := ih.range
    rw [priority]
    by_cases b : priority w r m<m
    · rw [if_pos b]
      exact ⟨by omega,ih.before,fun _ => ih.miss b⟩
    have e : priority w r m=m := by omega
    rw [if_neg b]
    by_cases t : w m=r m
    · rw [if_pos t]
      refine ⟨Nat.le_refl _,?_,fun l => False.elim (by omega)⟩
      intro i u
      by_cases v : i=m
      · rw [v,t]
      exact ih.before i (by omega)
    rw [if_neg t]
    exact ⟨by omega,fun i v => ih.before i (by omega),fun _ => t⟩

theorem equal (u : Winner w r m k) : k=m ↔ Match w r m := by
  constructor
  · intro e
    subst k
    exact u.before
  intro b
  have e := u.range
  by_cases l : k<m
  · exact False.elim (u.miss l (b _ l))
  omega

theorem unique (u : Winner w r m k) (v : Winner w r m i) : k=i := by
  have a := u.range
  have b := v.range
  rcases Nat.lt_trichotomy k i with l|e|l
  · exact False.elim (u.miss (by omega) (v.before _ l))
  · exact e
  exact False.elim (v.miss (by omega) (u.before _ l))

theorem all (r : Nat → Bool) (l : k≤m) :
    ∃w,priority w r m=k := by
  let w := fun i => if i=k then !r i else r i
  refine ⟨w,unique (winner w r m) ⟨l,?_,?_⟩⟩
  · intro i v
    rw [show w i=(if i=k then !r i else r i) by rfl,if_neg (by omega)]
  intro _
  simp [w]

end Rule30.WriteChain.Select.Bank.Vote.East.Index
