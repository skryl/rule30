import Rule30.CouplerStripeRiseOffsetReturn
import Rule30.CouplerStripeSelectBankVoteTrackClock

/-! Unrestricted clock matches can reach a given depth exactly
when the input agrees that far with some integer advance of the seed.
This is a claim about all clock matches, independent of scheduling. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Pass (x : Row) (s : Nat) (r : Int) :=
  ∃i,Visit x (tick s) i ∧ i<r

def Match (x : Row) (r : Int) :=
  ∃n : Nat,Shared r x (frame (Depth.base true) n)

def Wide (x : Row) :=
  ∀r : Int,∃t i,Track.Clock x t ∧ Visit x t i ∧ i<r

variable {x : Row} {s n m : Nat} {r : Int}

theorem cut (p : Pivot.Enabled x) (l : 0<s) :
    Pass x s r ↔ Shared r (frame x s) (Depth.base true) := by
  constructor
  · rintro ⟨i,g,h⟩ j e
    by_cases u : 0≤j
    · exact (clock p s j (by omega)).trans (fixed p j (by omega))
    exact (g.first.clear _ (by omega) (by omega)).trans (Depth.origin true _ (by omega)).symm
  intro c
  obtain ⟨i,g⟩ := visit p l
  refine ⟨i,g,?_⟩
  by_cases e : r≤i
  · have z := g.first
    have u := (c _ e).trans (Depth.origin true i z.neg)
    exact False.elim (Bool.noConfusion (z.bit.symm.trans u))
  omega

theorem returns (p : Pivot.Enabled x) (s : Nat) (r : Int) :
    ∃n : Nat,Shared r (frame x (s+n)) x := by
  let m := (-r).toNat
  have e : s≤2^m*s := by
    have l := Nat.mul_le_mul_right s (show 1≤2^m from Nat.pow_pos (by decide))
    rwa [Nat.one_mul] at l
  refine ⟨2^m*s-s,?_⟩
  rw [Nat.add_sub_of_le e]
  exact fun _ h => recurringRay p m s _ (by unfold m;omega)

theorem rewindAt (p : Pivot.Enabled x) (l : 0<s) (b : Pass x s r) : Match x r := by
  obtain ⟨n,h⟩ := returns p s r
  have c := ((cut p l).mp b).after (tick n)
  change Shared r (frame (frame x s) n) _ at c
  rw [add] at c
  exact ⟨n,fun j e => (h j e).symm.trans (c j e)⟩

theorem forwardAt (p : Pivot.Enabled x) (b : Match x r) :
    ∀t : Nat,∃s : Nat,t<s ∧ Pass x s r := by
  intro t
  obtain ⟨n,h⟩ := b
  let m := n+t+(-r).toNat
  have e := after m 0
  let s := unit m 0-n
  have q : s+n=unit m 0 := by unfold s;unfold m at *;omega
  have l : t<s := by unfold s;unfold m at *;omega
  refine ⟨s,l,(cut p (by omega)).mpr ?_⟩
  have c := h.after (tick s)
  change Shared r (frame x s) (frame (frame (Depth.base true) n) s) at c
  rw [add,Nat.add_comm n s,q] at c
  have a : -14-↑m≤r := by unfold m;omega
  exact fun j v => (c j v).trans (returnAt Pivot.original a 0 j v)

theorem wide (p : Pivot.Enabled x) : Wide x ↔ ∀r : Int,Match x r := by
  constructor
  · intro h r
    obtain ⟨t,i,c,v,l⟩ := h r
    obtain ⟨s,u,e⟩ := (Track.exactClock p _).mp c
    subst t
    exact rewindAt p u ⟨i,v,l⟩
  intro h r
  obtain ⟨s,u,i,v,l⟩ := forwardAt p (h r) 0
  exact ⟨tick s,i,(Track.exactClock p _).mpr ⟨s,u,rfl⟩,v,l⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
