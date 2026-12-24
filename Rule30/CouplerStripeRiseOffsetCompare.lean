import Rule30.CouplerStripeRiseOffsetRanks
import Rule30.CouplerStripeRiseOffsetShift

/-! If a row is out of phase with the seed, compare the first
mismatch with the marker for a given rank. Only one rank can skip
past the mismatch. Every sufficiently high rank stops right there. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Mismatch (x : Row) (a b : Nat) (r : Int) : Prop where
  limit : r< -14
  point : Diff (frame x a) (frame (Depth.base true) b) r

variable {x : Row} {a b m n s v : Nat} {i j r : Int}

theorem mismatch (p : Pivot.Enabled x) (a b : Nat) (d : ¬Aligned x a b) :
    ∃r,Mismatch x a b r := by
  obtain ⟨r,l,u⟩ := differ (common (shifted p a) (shifted Pivot.original b)) d
  exact ⟨r,l,u⟩

theorem Mismatch.compare (d : Mismatch x a b r) (p : Pivot.Enabled x)
    (k : Rank m j) (u : Visit x (tick s) i) (e : s+b=a+unit m v) :
    (r<j → i=j) ∧ (j<r → i=r) ∧ (j=r → i<r) :=
  (diffAt p d.point e).controls (by have := d.limit;omega) u.first (k.occurs v).first

theorem Mismatch.skip (d : Mismatch x a b r) (p : Pivot.Enabled x)
    (u : Visit x (tick s) i) (e : s+b=a+unit m v) : i<r ↔ Rank m r := by
  obtain ⟨j,k⟩ := rank m
  obtain ⟨w,y,z⟩ := d.compare p k u e
  constructor
  · intro l
    by_cases f : j=r
    · rwa [←f]
    by_cases g : r<j
    · have := w g;omega
    have := y (by omega)
    omega
  intro h
  exact z (k.unique h)

theorem Mismatch.only (d : Mismatch x a b r) (p : Pivot.Enabled x)
    (u : Visit x (tick s) i) (e : s+b=a+unit m v) (l : i<r)
    {t w : Nat} (f : Visit x (tick t) j) (g : t+b=a+unit n w) (h : j<r) : m=n :=
  ((d.skip p u e).mp l).only ((d.skip p f g).mp h)

theorem Mismatch.stop (d : Mismatch x a b r) (p : Pivot.Enabled x)
    (l : -15-↑m<r) (e : s+b=a+unit m v) (c : 0<s) : Visit x (tick s) r := by
  obtain ⟨i,u⟩ := visit p c
  obtain ⟨j,k⟩ := rank m
  rw [(d.compare p k u e).2.1 (by have := k.depth;omega)] at u
  exact u

theorem readAt (d : Aligned x a b) (p : Pivot.Enabled x)
    (k : Rank m j) (e : s+b=a+unit m v) (c : 0<s) : Visit x (tick s) j := by
  apply observed p c
  change First (frame x s) j
  rw [sameAt p d e]
  exact (k.occurs v).first

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
