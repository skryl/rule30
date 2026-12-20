import Rule30.BobbinRelayRailTwinPrimed
import Rule30.BobbinRelayRailTwinLiveBoot

/-! A repeatable selector preserving two independent markers while advancing the rear by 22 or 23. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def bits : Nat := 0xc2a2e3fe53b4b11a6b696234dfd31469b68f767901eba9bc18525c6a06fe98a34dfd31469afe98a34dfd31469afe98cefc7fae1f2f76fb877f0b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971e0c2930efe1525c6a06fe98cefc7fae1f2f76fb874224126204d7f4b19df8ff5c3e501eadb3c80f5b679407adc4160149874224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1dfc2c35da135b4b00ef13d5d9e49b08b8f06145e4469bfa5961901eb7105805261d830a4c3b0615261d830a4c3b0615261d830a4c3b0615261d0890498813532899f293d40c45f0a8b8ff94ed2c469b68f767901eba9bc18525c6a06fe98cefc7fae1f2f76fb877f0b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f503117
def record : Tape := bits.testBit

def marker (a : Bool) := if a then digits "021201212" else digits "012120200"

def before := digits "0202121212100"
def tail (b : Bool) := if b then digits "2122221212" else digits "20202"
def rear (b : Bool) := before ++ tail b

def head (a b : Bool) : Nat :=
  0x1123740c821 ^^^ (a.toNat <<< 28) ^^^ (b.toNat <<< 11)

def seed (a b : Bool) (s : Tape) :=
  Rec.concat (head a b).testBit 46 (Growth.Repeat.unscan before s)

def frame (a b : Bool) (s : Tape) := steps (seed a b s) 13

theorem run {x : Tape} {n i : Nat} {a : Bool} {s : Forward.Track}
    (hn : 2≤n) (e : Forward.inspect pulse (marker a) s bits 0 pulse (marker a)=true)
    (l : Forward.length s=2932) (r : Forward.gain s=15*132)
    (h : Primed x n pulse (15*i) (marker a)) (w : Window x n 2932 record) :
    Primed x (n+2932) pulse (15*(i+132)) (marker a) := by
  have z := Primed.advance (s:=s) (k:=i) hn e h (by rw [l];exact w)
  rw [l,r,Nat.add_zero (15*i),←Nat.mul_add] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
