import Rule30.Plan.Packed

/-!
A finite strip traveling with the left edge. The literal is just one
candidate row. The kernel checks its cycle and the certificates used
to synchronize any row with a leftmost 1.
-/
namespace Rule30.Transit.Sync
open Plan.Packed (ones)

def width := 6144

def initial : Nat :=
  0xa3ee00d6760c54361d66bd9935cd3871727ebf02ed3965f57623695c47a80431e8beed0d0e2834276f41092733f36db0068b0463c11756d678d74a95c9a70d1b85e533a3c10d27bd6cdd65d0ef5411a4fe87274a3a54e6d67973efcdbf1733a049bc43998afb82735cf918f4d68098113bcac4c73cb3c82909dd307e88d0b4f05e7cb66288d5dbcbe2e5f4f8464f2afe64802f565be4b15b9924bd1ccb66188ff687d48df3cf2e9f58827a55b34b742dba098d2f75c44fbca9aaed1c0aefd9c0bb0baf005b2a2ec574576e3575ac3518bb08b4ebc42388eaae04bf067066efc96a6187ebe283358ebff207fce0b14e7f1822a2b2831ac1d926dc2d90142333872167326aa107ab0347c557d6d5d1636c0baf47025a3daa0473665853b968c3e0c3638e075f7b2752fc93e0e8031fed63cb8debd0bc97ea346d2ac6e219e8206a1f9103c092b8fbfb64f3bf4d9da4122ee8743627db810b721c32f160ad90de6b3882036a34890db191312ab17dc0fc01cc86ac2bb1146412001cc377ff373d68fa54a08c0ad3db31f59f099ffd284e50b6228dde1c70daa82c342b025c330b59ce2c2fc46181aa85fc9c4fd3be875db2cb769a1e9b8015e385c2d2f960e6daef409132427836cd97d1625b7d96b3750220699869c458684d9806a3b0cddb8b8c449568ce9f14bba6ad1f43af955f0a80cfc5e1ecf346a8bbd585f723f28a2543312a219c81c68e756794f0a95c809c80fb8dacb2ce92946409a601b719b95b6afe4412afbd5795742595c578f9c9b3f81a1d1070ab25c674df27d52143f968c87901f67f5244a594adf9758073149f7227f04ddeea3ac426d3a4521cb2b3ce6c240575c54b7a1ef9c07ae0e8d9b21711086d04a01e571875181c3450c6b9a4ff45e324df0e8543b9a0bd17c464801aef2a308ecafc3633cd44bc0f11c9878d13725e954eafb8011d7dcb279df977e01847bff5d0ace8f61a1e797730b7e4dc69286147cfb6461c3e4ccd5874f7bb7a28f41af1997e06dbc0bcd0da1c3ce18a07f6a7619c1a9f4f2d100a1caedaaeaaaefaae937c2054391705126f7442f1e713

def advance (w : Nat) := ((w <<< 2) ^^^ ((w <<< 1) ||| w)) &&& ones width

def cycle : Nat → Nat
  | 0 => initial
  | n+1 => advance (cycle n)

def wall (t : Nat) := cycle (t%16)

def lights : Nat → Nat
  | 0 => 0
  | n+1 => lights n ||| wall n

def free (j u : Nat) :=
  ∀ s : Fin 16, ((wall (s.val+u) ^^^ wall s.val) &&& ones (j+1)) = 2^j

instance (j u : Nat) : Decidable (free j u) := by unfold free; infer_instance

theorem checked :
    (∀ s : Fin 16, (wall s.val).testBit 0=true ∧
      advance (wall s.val)=wall (s.val+1)) ∧
    (lights 16 ||| (2^2 ||| 2^7 ||| 2^28 ||| 2^399)) = ones width ∧
    free 3 1 ∧ free 8 2 ∧ free 29 4 ∧ free 400 8 := by decide +kernel

end Rule30.Transit.Sync
