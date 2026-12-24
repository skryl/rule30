import Rule30.CouplerStripeRiseOffsetClock

/-! The same marker appears at every odd multiple of a doubled
launch date. As the power of two increases, that marker always moves
strictly west, even when the associated data slot repeats once. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def unit (m v : Nat) := 2^m*(2*v+1)

def Rank (m : Nat) (r : Int) := ∃k a,At m k a ∧ spot k a=r

variable {i j : Int} {m n : Nat}

theorem positive (m v : Nat) : 0<unit m v :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

theorem rank (m : Nat) : ∃r,Rank m r := by
  obtain ⟨k,a,h⟩ := existsAt m
  exact ⟨_,k,a,h,rfl⟩

theorem Rank.unique (p : Rank m i) (q : Rank m j) : i=j := by
  obtain ⟨k,a,h,rfl⟩ := p
  obtain ⟨l,b,g,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := Rise.unique h g
  rfl

theorem Rank.next (p : Rank m i) (q : Rank (m+1) j) : j<i := by
  obtain ⟨_,_,h,rfl⟩ := p
  obtain ⟨_,_,g,rfl⟩ := q
  exact earlier h g

theorem Rank.farther (p : Rank m i) (q : Rank n j) (e : m≤n) :
    j+↑n≤i+↑m := by
  induction n generalizing j with
  | zero => rw [show m=0 by omega] at p ⊢;rw [p.unique q];omega
  | succ n ih =>
    by_cases f : m=n+1
    · subst m;rw [p.unique q];omega
    obtain ⟨a,v⟩ := rank n
    have := ih v (by omega)
    have := v.next q
    omega

theorem Rank.only (p : Rank m i) (q : Rank n i) : m=n := by
  by_cases d : m≤n
  · have := p.farther q d;omega
  have := q.farther p (by omega)
  omega

theorem Rank.depth (p : Rank m i) : i+↑m≤ -15 := by
  obtain ⟨k,a,h⟩ := existsAt 0
  have e := Rank.farther (i:=spot k a) (m:=0) ⟨k,a,h,rfl⟩ p (by omega)
  have := h.1
  have := Depth.nearSpot k a
  omega

theorem unitTick (m v : Nat) :
    tick (unit m v)=Depth.period (m+4)*2*v+Depth.period (m+4) := by
  rw [tick,unit,←Nat.mul_assoc,←Pivot.period,Nat.mul_add,←Nat.mul_assoc,Nat.mul_one]

theorem Rank.occurs (p : Rank m i) (v : Nat) :
    Visit (Depth.base true) (tick (unit m v)) i := by
  apply observed Pivot.original (positive m v)
  obtain ⟨k,a,h,rfl⟩ := p
  rw [unitTick]
  have q := fromGap h.2
  have c := ((Depth.prefixCycle h.2).double.times v).later (Depth.period (m+4))
  exact ⟨q.neg,(c _ (Int.le_refl _)).trans q.bit,
    fun z u l => (c _ (by omega)).trans (q.clear z u l)⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
