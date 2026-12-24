import Rule30.CouplerStripeSelectBankVoteEastStripGuard

/-! The first n transfers have a common finite lag at all
sufficiently deep slots. Both bounds are independent of the seed
length, actual guard bits and the arbitrary western continuation. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)

def lag : Nat → Nat
  | 0 => 0
  | n+1 => lag n+width (11+2*lag n)+n+1

def required : Nat → Nat
  | 0 => 0
  | n+1 => required n+settle (11+2*lag n)

def cutoff (n : Nat) := required n+lag n

attribute [local irreducible] lag required width settle

variable {x y : Row} {j n : Nat} {p : Point}

theorem issued (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x) (n : Nat) :
    Flow.Transfer y (place p n) (Bridge.date y j p n)
      (Flow.pause y j (Depth.slot p.slot) (Bridge.first p) n) := by
  have z := h.size
  have e := Flow.negative p.slot
  have f := Flow.inherits (beacon h) (Route.east a u) (by omega)
  exact Flow.issued f (by omega) _ _

theorem bounded (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x) (l : required n≤p.slot) :
    Bridge.date y j p n≤Bridge.first p+lag n := by
  induction n with
  | zero => rw [lag,Nat.add_zero];exact Nat.le_refl _
  | succ n ih =>
    rw [required] at l
    have t := ih (by omega)
    have s : Bridge.first p≤Bridge.date y j p n := Flow.afterStart ..
    obtain ⟨r,v,w,c⟩ := near h a u (by omega : settle (11+2*lag n)≤p.slot) s t n
    have f := waitBound (issued h a u n).toFirst v c
    rw [lag,Bridge.date,Flow.nextDate,Flow.endAt]
    unfold Bridge.date at t
    omega

theorem early (h : Seed x j) (a : Bridge.Ready x p)
    (u : Shared (Depth.slot p.slot+1) y x) (l : cutoff n≤p.slot) :
    Bridge.date y j p n<p.tick*3 := by
  unfold cutoff at l
  have f := sourceTime p
  have e := budget h (show Visit x p.tick p.slot p.side from a)
  have b := bounded h a u (by omega : required n≤p.slot)
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
