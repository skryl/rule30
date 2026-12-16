import Rule30.CanalBallotPendingSource
import Rule30.CanalBallotJunctionSeed

/-! On the phase-11 field, use +9 for the third input.
The returned head and pending slot at tick 53 are distinct from
the next decision at tick 64. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Gate (alter toward)
set_option Elab.async false

def stock : Nat :=
  0x343a3761b3cb25a8994e3cfe56f7b9a381e908475a6117ce74a5d9d839cbde2726273c21bcfdbce3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e20e18
def data (p q c : Bool) := stock+Junction.bits (!p) q false+(c.toNat <<< 8)
def bank (p q c : Bool) := 0xb43a3761b3+(data p q c <<< 41)
def firstWord (p q c : Bool) := Gate.advance 53 12 (bank p q c)
def prior (p q c u : Bool) := alter (firstWord p q c) 18 u
def secondWord (p q c u : Bool) := Gate.advance 11 65 (prior p q c u)
def tail (p q c u v : Bool) := alter (secondWord p q c u) 26 v

def late (p q v : Bool) := if v && !bit p q then 13 else 0

def check (p q c u v : Bool) : Bool :=
  let z := tail p q c u v
  if !admissible u v then true
  else if active p q c u v then inspect sends (65+late p q v) 76 z
  else inspect sleeps 496 76 z

set_option maxRecDepth 8600
set_option maxHeartbeats 22000000

theorem stageOne : ∀ p q c : Bool,
    toward 53 12 (bank p q c) (firstWord p q c)=true ∧
    (firstWord p q c).testBit 18=bit p q ∧
    (firstWord p q c).testBit 45=(!wait p q c) := by decide +kernel

theorem stageTwo : ∀ p q c u : Bool,
    toward 11 65 (prior p q c u) (secondWord p q c u)=true ∧
    (secondWord p q c u).testBit 26=(!active p q c u false) := by decide +kernel

theorem checked (p q c u v : Bool) : check p q c u v=true := by
  cases p <;> cases q <;> cases c <;> cases u <;> cases v <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
