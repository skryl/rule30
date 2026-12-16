import Rule30.WatchHeadCanalRun

/-! The three altered sites of the phase-11 natural medium cannot
by themselves select a first contact against an arbitrary suffix. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Station

def natural : Nat := 0x63e6e22f16

def flipped (m : Fin 8) :=
  natural ^^^ (2^23*(m.val.testBit 0).toNat) ^^^
    (2^29*(m.val.testBit 1).toNat) ^^^ (2^40*(m.val.testBit 2).toNat)

def extension (m : Fin 8) (z : Nat) := flipped m+2^41*z
def row (b : Int) (m : Fin 8) (z : Nat) := lay b 11 (extension m z)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem natural_medium (i : Nat) (h : i<41) :
    natural.testBit i=ground 11 (532-i) := by
  have a : ∀ j : Fin 41, natural.testBit j.val=ground 11 (532-j.val) := by decide +kernel
  exact a ⟨i,h⟩

theorem same_prefix (b : Int) (m : Fin 8) (z : Nat) :
    Has (row b m z) (b+1) 41 (flipped m) := by
  have u : ∀ k : Fin 8, flipped k<2^41 := by decide +kernel
  intro i h
  rw [row,upper,extension,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (u m),if_pos h]

private theorem locks : ∀ m : Fin 8, inspect sleeps 301 11 (extension m 0x3d9)=true :=
  by decide +kernel

theorem all_quiet (b : Int) (m : Fin 8) : Off (row b m 0x3d9) b :=
  silent (locks m) b

def release (m : Fin 8) :=
  if m.val=0 then 143 else if m.val=4 || m.val=5 then 247
  else if m.val=6 then 208 else 156

private def rings (p z : Nat) := !clock p && z.testBit 0

private theorem alarms :
    ∀ m : Fin 8, inspect rings (release m) 11 (extension m 0x807)=true := by decide +kernel

theorem all_send (b : Int) (m : Fin 8) : First (row b m 0x807) b (release m) := by
  obtain ⟨h,y,e,u⟩ := inspected (alarms m) b
  rw [rings,Bool.and_eq_true,Bool.not_eq_true'] at e
  refine ⟨?_,fun i hi => (h.1 _ hi).2⟩
  rw [row,u,hit,(lower b (11+release m) y).current,top]
  exact e

end Station
end Rule30.Coupler
