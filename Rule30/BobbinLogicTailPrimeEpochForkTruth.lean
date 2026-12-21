import Rule30.BobbinLogicTailPrimeEpochForkData

/-!
All 256 three-input truth tables occur at fixed raw addresses on
each visit to the bank. This list of 13-bit indices is common to
all programs and all three bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Bank

def index (c d e : Bool) := c.toNat+2*d.toNat+4*e.toNat
def probes : Nat := 0x11c835d187637f1b0b07b833d07e0bf409b1ccfee3231ab83635f820f3b994e3561cbb349ad5d01665722b8a0d8a63a70a7829c4965f40ea732c1a6594eb26aac20689f11b990c8765132718f1c81e130d92079c18e120d7477cd38f37707987ac7b62b70bd85f37b1f0b0958a803d9b5311597bcb1e0ff175960c85659f1359ba3659afb3578b035c81073a1878cf8e2470d782bcc6e17726d933c92e0e8f2e6b0e56e25c0fe6fbc6766e73b7a07d5763f3065867c2be7a8dea6afc90e418dc0073d4f6277127871ca961130a38f8c3160b743592bc6b62733f38bb03d1be71038303621b3b47b8b2c68614b1178caca8610709f93235e82471b585b35a9c6f0d9a45c8a6f7f09d8d8c1ce227387a16c4a6d50086736c4f62b0dd86b6c1deb5f1f3885c8661871078fdc406850e10080c1f641ceb46b8ce7e2c7291968ed1e3b72058dd35a1b1b12184203e1d3b4458e7c3563936a78afc4ae30b31f9273599b87197bfd38a825f35f86fd23615b1dd87ecbb615712d845ca3e920de66ffc4162980fa6d1c47e11f353b36cd663970599c9ce8e2e4d5a6b1c976140dce000
def probe (g : Fin 256) := (probes >>> (13*g.val))%8192

private theorem checks : ∀g : Fin 256,
    probe g<width ∧ ∀c d e : Bool,
      (word c d e).testBit (probe g)=g.val.testBit (index c d e) := by
  decide +kernel

def Displays (x : Row) (c d e : Bool) :=
  ∀g : Fin 256,x (probe g)=g.val.testBit (index c d e)

theorem display {x : Row} {c d e : Bool} (h : Holds x width (word c d e)) :
    Displays x c d e :=
  fun g => (h.known _ (checks g).1).trans ((checks g).2 c d e)

theorem ports :
    probe 170=65 ∧ probe 204=121 ∧ probe 240=6198 ∧ probe 120=6331 ∧
    probe 128=6392 ∧ probe 127=6242 ∧ probe 150=6585 ∧ probe 59=7587 := by
  decide +kernel

end Bank
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
