import Rule30.QuickMixerArrival
namespace Rule30.Quick.Seven.Mixer
def storedWord (b : Bool) : Nat :=
  0xbfa3e03fd50bfefc64000000000f8a5ea4971c8a85a56813bdd5666e119621c29afd12600c1d8078d9fd0e5d64726ad699211135a5994671e652843804000003a2383d4a3acc6046e05c8f3af80000098a5e718880f6a0d70381f02809a9aa8 ||| (b.toNat <<< 744)
def index (b : Bool) := if b then 28 else 26
set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

theorem measured : ∀ b : Bool, check (Sampler.resume (storedWord b)) (index b)=true := by
  decide +kernel

end Rule30.Quick.Seven.Mixer
