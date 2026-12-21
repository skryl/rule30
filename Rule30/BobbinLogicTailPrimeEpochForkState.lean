import Rule30.BobbinLogicTailPrimeEpochForkPrefix

/-!
One choice at 65 selects the next persistent flip at address 115
or 121. No eastern initial cells are constrained in the settling
theorem. A separate three-literal arrangement sets the phase of
that flip to the selected one of two operand bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


def control (c : Bool) := 0xc37c7f91c0da0cfc ||| (c.toNat <<< 65)
def address (c : Bool) := if c then 115 else 121
def early (c : Bool) :=
  if c then 0x3d24104cd45a6c37c7f91c0da0cfc else 0x26e857a1aa736cc37c7f91c0da0cfc
def state (c d : Bool) :=
  if c then
    if d then 0x37bd24104cd45a6c37c7f91c0da0cfc else 0x13d24104cd45a6c37c7f91c0da0cfc
  else
    if d then 0x226e857a1aa736cc37c7f91c0da0cfc else 0x26e857a1aa736cc37c7f91c0da0cfc

def program (c a b : Bool) :=
  control c ||| (7 <<< 66) ||| (a.toNat <<< 77) ||| (b.toNat <<< 70)
def pick (c a b : Bool) := if c then b else a

private theorem lock : ∀c : Bool,
    Covers (motion (exactBand 66 (control c)) 90) (address c) (early c) := by
  unfold Covers
  decide +kernel

private theorem finish : ∀c d : Bool,
    Covers (motion (exactBand (address c+1) (extra (address c) (early c) d)) 18)
      122 (state c (!d)) := by
  unfold Covers
  decide +kernel

private theorem toggle : ∀c d : Bool,
    Covers (motion (exactBand 122 (state c d)) 6) 122 (state c (!d)) := by
  unfold Covers
  decide +kernel

private theorem choose : ∀c a b : Bool,
    Covers (motion (exactBand 122 (program c a b)) 108) 122 (state c (pick c a b)) := by
  unfold Covers
  decide +kernel

variable {x : Row} {a b c d : Bool}

theorem settles (h : Holds x 66 (control c)) :
    ∃d, Holds (ray x 108) 122 (state c d) := by
  have p := h.later (by decide : 3∣90) (lock c)
  refine ⟨!(ray x 90 (address c)),?_⟩
  rw [show 108=90+18 by rfl,Carrier.add]
  exact p.extend.later (by decide) (finish c _)

theorem selects (h : Holds x 122 (program c a b)) :
    Holds (ray x 108) 122 (state c (pick c a b)) :=
  h.later (by decide) (choose c a b)

theorem cycle (h : Holds x 122 (state c d)) :
    Holds (ray x 6) 122 (state c (!d)) :=
  h.later (by decide) (toggle c d)

theorem repeats (h : Holds x 122 (state c d)) (k : Nat) :
    Holds (ray x (12*k)) 122 (state c d) := by
  induction k with
  | zero => rw [Nat.mul_zero,Transit.Wake.start];exact h
  | succ k ih =>
    rw [Nat.mul_succ,show 12*k+12=12*k+6+6 by omega,Carrier.add,Carrier.add]
    have q := cycle (cycle ih)
    rwa [Bool.not_not] at q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
