import Rule30.CouplerStripeRiseStopBound
import Rule30.CouplerStripeRiseStopArrival

/-! The token reaches the depth of every existing visit or a
deeper one. A finite number of strict contacts takes it to the
deepest marker on any bounded run. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {s t k : Nat} {i : Int} {a : Bool}

theorem chase (p : Pivot.Enabled x) (z : Track.Follow x s k a)
    (c : Track.Clock x t) (y : Visit x t i) (l : s≤t) :
    ∃u j b,u≤t ∧ Track.Follow x u j b ∧ spot j b≤i := by
  generalize d : t-s=n
  induction n using Nat.strongRecOn generalizing s k a with
  | ind n ih =>
    by_cases e : spot k a≤i
    · exact ⟨s,k,a,l,z,e⟩
    obtain ⟨_,w,h⟩ := actual p z
    have f : s<t := by
      by_cases u : s=t
      · subst s
        have := h.unique y
        omega
      omega
    have m : Track.Meets x k a (t+k) := (strict p c (by omega) y).mpr (by omega)
    obtain ⟨v,r,g⟩ := firstContact f m
    obtain ⟨j,b,u⟩ := advance p z g
    have := g.after
    exact ih (t-v) (by omega) u r rfl

theorem earliest (p : Pivot.Enabled x) (d : Last x i) :
    ∃s k a,Track.Follow x s k a ∧ spot k a=i := by
  obtain ⟨t,l,v⟩ := d.1
  have c : Track.Clock x (tick t) := (Track.exactClock p _).mpr ⟨t,l,rfl⟩
  obtain ⟨k,a,g⟩ := start p
  obtain ⟨s,j,b,_,z,w⟩ := chase p g c v (Track.first p c)
  obtain ⟨clock,_,u⟩ := actual p z
  obtain ⟨n,r,y⟩ := (Track.exactClock p _).mp clock
  subst s
  have := d.2 _ ⟨_,r,u⟩
  exact ⟨_,j,b,z,by omega⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
