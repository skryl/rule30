import Rule30.BobbinRelayRailTwinStagePack

/-! A fixed transfer retires the rear marker into the count and reuses the front marker as a live speed selector. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def enterBits : Nat := 0x30b0d7684d6d2c03bc4f5767926c22e3c1854971e0c2930efe161aed09ada58a34d6d2c469bfa58a34db47bb3c80f5b67949eaecf203d6d9e49b08b8f06145e4469bfa5961901eb7105805261d0890498813532899f293d40c45f0a8b8ff94ed2c469b68f767901eba9bc18517911a6fe9628d36d1eecf203d5b67926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f503117
def enter : Tape := enterBits.testBit
def nextBits : Nat := 0x18586bb426b69601de27abb3c9361171e0c2a4b8f06149877f0b0d7684d6d2c51a6b696234dfd319df8ff5c3e501eadb3ca03d7537830a4b8d40dfd319df8ff5c3e5eedf70efe161aed09ada5807789eaecf24d845c7830a92e3bf8545c760c2a2e3fe53b4b11a6da3dd9e49b08b8f06145e4469bfa5961901eb7105805261d0890498813532899f293d40c45f0a8b8ff94ed2c469b68f767901eaecf203d70f97bb7dc3bf8549877f0a8b8ec18586bb426b69601de27abb3c9361171e0c28bc88d37f4b2c3203d6e20b00a4c3a1120931026bfa6204d6d2c469afe96204d6d2c51a6bfa58cefc7fae1f2f76fb877f0b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adb3c80f5c3e501eadc41601498760c2a4b8d40dfd319df8ff5c3e501eb87ca4f576797bb7dc3bf8586bb426b69601de27abb3c9361171e0c28bc88d37f4b2c3203d6e20b00a4b8d40dfd31469afe96586407adb3ca03d7537830a4b8d40dfd319df8ff5c3e5eedf70efe161aed09ada5807789eaecf293d5d9e501eaecf24d845c760c292e3c185261d830a92e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1df
def after : Tape := nextBits.testBit

def lead (a : Bool) := if a then digits "012201212" else digits "012200212"
def endMark := digits "2221022102020002121212"

theorem advance {x : Tape} {n i l w g : Nat} {a b : Trace} {s : Forward.Track}
    (hn : 2≤n) (e : Forward.inspect pulse b s w 0 pulse a=true)
    (size : Forward.length s=l) (r : Forward.gain s=15*g)
    (h : Primed x n pulse (15*i) a) (p : Window x n l w.testBit) :
    Primed x (n+l) pulse (15*(i+g)) b := by
  have z := Primed.advance (s:=s) (k:=i) hn e h (by rw [size];exact p)
  rw [size,r,Nat.add_zero (15*i),←Nat.mul_add] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
