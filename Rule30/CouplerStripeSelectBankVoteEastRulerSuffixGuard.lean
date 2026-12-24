import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixIndex

/-! A guard bit records whether the next transfer is
immediate. A high prevents dependence on the current source for
one tick. A low admits exactly that dependence. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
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
open Block (Base Setup Phase Operation period atBlock Tracks)

def pauseAt (x : Row) (j : Nat) (r : Point) (d : Nat) :=
  Flow.pause x j (Depth.slot r.slot) (Bridge.first r) d

def openAt (x : Row) (j : Nat) (r : Point) (d : Nat) :=
  decide (pauseAt x j r d=0)

def control (x : Row) (j : Nat) (q : Nat → Point) (k t i : Nat) :=
  openAt x j (send (q k) t) (tap (q k) (q (lift k i)))

def signal (x : Row) (j : Nat) (q : Nat → Point) (k t i : Nat) :=
  right x (Bridge.date x j (send (q k) t) (tap (q k) (q (lift k i))))
    (Bridge.marker (q (lift k i)))

variable {x : Row} {j k t i : Nat} {p r : Point} {q : Nat → Point}

theorem open_guard (h : Seed x j) (a : Bridge.Ready x r) (d : Nat) :
    openAt x j r d=(!right x (Bridge.date x j r d) (place r d+1)) := by
  have v := ((Bridge.chain h a).issued d).toFirst
  have u : pauseAt x j r d=0 ↔ right x (Bridge.date x j r d) (place r d+1)=false :=
    Flow.immediate v
  rw [openAt]
  exact (show ∀d : Nat,∀b : Bool,(d=0 ↔ b=false) → decide (d=0)=(!b) by
    intro d b z;cases b <;> simp at z ⊢ <;> simp [z]) _ _ u

theorem active (a : Levels x p q) (h : Seed x j) (k t i : Nat) :
    control x j q k t i=(!signal x j q k t i) := by
  have u := a.far h (show k<lift k i by unfold lift;omega)
  rw [control,open_guard h (sent h (a.visits k) t),signal]
  exact congrArg _ (congrArg _ (site _ _ u).symm)

theorem first_guard (a : Levels x p q) (h : Seed x j) (t : Nat)
    (u : (q k).slot=(q (lift k i)).slot) :
    control x j q k t i=true ↔ pauseAt x j (send (q k) t) 0=0 := by
  have g := a.far h (show k<lift k i by unfold lift;omega)
  rw [control,(entry _ _ g).mpr u,openAt,decide_eq_true_iff]

theorem answered (t : Nat) (u : (q k).slot<(q (lift k i)).slot) :
    control x j q k t i=true ↔ Relay.Immediate x j (send (q k) t) (index (q k) (q (lift k i))) := by
  rw [control,ordinary _ _ u,openAt,decide_eq_true_iff]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
