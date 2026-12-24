import Rule30.CouplerStripeSelectBankVoteEastRulerProgramRestore

/-! The timing program and the literal initial block
are interchangeable prefix by prefix. Reversing a program bit
changes an actual guard decision on every restoration. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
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

variable {x y : Row} {n s m k : Nat} {u v : Nat → Bool}

theorem same (a : Holds x u n) (b : Holds y v n) (l : k≤n) :
    Index.Match u v k ↔ Shared (Flow.site (start n) k+1) x y := by
  have h : Shared (start n+1) x y := fun _ z => unchanged a b _ (Or.inr (by omega))
  constructor
  · intro e
    refine Flow.recover (beacon b.seed) (room n) h 0 k ?_
    intro i d
    rw [a.bits _ (by omega),b.bits _ (by omega),e _ d]
  intro f i d
  rw [←firstWord a (by omega : i<n),←firstWord b (by omega : i<n),control,control,
    Flow.equalPause (i:=start n) f _ _ _ (by unfold Flow.site;omega)]

theorem changed (a : Holds x u n) (b : Holds y v n) (e : Index.Match u v k)
    (l : k<n) (g : u k≠v k) :
    Shared (Flow.site (start n) k+1) x y ∧
    x (Flow.site (start n) k)≠y (Flow.site (start n) k) := by
  have z := (same a b (Nat.le_of_lt l)).mp e
  refine ⟨z,?_⟩
  intro f
  have c : Shared (Flow.site (start n) k) x y := by
    intro j l
    by_cases d : j=Flow.site (start n) k
    · rwa [d]
    exact z j (by omega)
  have f' : Shared (Flow.site (start n) (k+1)+1) x y := by
    rw [Flow.nextSite,Int.sub_add_cancel]
    exact c
  exact g ((same a b l).mpr f' _ (Nat.lt_succ_self k))

theorem injective (a : Holds x u n) (b : Holds x v n) : Index.Match u v n :=
  (same a b (Nat.le_refl n)).mpr (fun _ _ => rfl)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
