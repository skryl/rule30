import Rule30.BobbinRelayRailTwinStageLatch
import Rule30.BobbinRelayRailTwinStageCycle

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


/-! A single packed window suffices before the 26-tick comparison. -/
def literal : Nat :=
  0x6204d4ca267ca4f570f949eaecf203d40c45f0a8b8ff94ed2c469b68f767901eaecf203d5b67901eaecf203d5b67901eba9bc18525c6a06fe98cefc7fae1f2f76fb877f0b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f503117c2a2e3fe53b4b11a6b696234dfd31469b68f767901eba9bc18525c6a06fe96586407adb3ca03d7537830a4b8ec18545c7830a92e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1dfc2c35da135b4b00ef13d5d9e49b08b8f06145e4469bfa588d37f4b1469bfa588d37f4b1469bfa588d37f4b1469bfa5961901eb7105805261d0890498813532899f293d40c45f0a8b8ff94ed2c469b68f767901eba9bc18525c6a06fe98cefc7fae1f2f76fb877f0b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc416014987422412

private theorem mask (b : Bool) :
    Repeat.manyBits (if b then active.take 26 else common) literal % 2^2932 =
      (if b then special else Stage.bits) % 2^2932 := by cases b <;> decide +kernel

private theorem images (b : Bool) :
    ∀ i<2932,fillTrace (if b then active.take 26 else common) literal.testBit i=
      (if b then special else Stage.bits).testBit i := by
  intro i hi
  have h := congrArg (fun m : Nat => m.testBit i) (mask b)
  simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using h

theorem literal_ok (i : Nat) (hi : i<2932) : program i=literal.testBit i := by
  have h := Zero.Cycle.undo (images false) common i hi
  change Repeat.unscan common (fillTrace common literal.testBit) i=program i at h
  rw [Repeat.unpacked] at h
  exact h.symm

theorem early {y : Tape} {n j : Nat} {b : Bool} (h : At y n (history j b)) :
    trace y n 26=if fire j b then active.take 26 else common := by
  cases b with
  | true => exact (At.take (a:=common) (b:=sleep.drop 26) h).1
  | false =>
    cases j with
    | zero => exact (At.take (a:=active.take 26) (b:=active.drop 26) h).1
    | succ j =>
      cases j with
      | zero => exact (At.take (a:=common) (b:=active.drop 11) h).1
      | succ j => exact (At.take (a:=common) (b:=pulse.drop 11 ++ train pulse active j) h).1

theorem select {x : Tape} {n j : Nat} {b : Bool}
    (h : At (steps x 26) n (history j b)) (w : Window x n 2932 program) :
    Window (steps x 26) n 2932 (if fire j b then special else Stage.bits).testBit := by
  intro i hi
  have e : ∀ i<2932,drop x n i=literal.testBit i := fun k l => (w k l).trans (literal_ok k l)
  change drop (steps x 26) n i=_
  rw [Repeat.before,early h,fillLocalMany e _ i hi]
  exact images _ _ hi

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
