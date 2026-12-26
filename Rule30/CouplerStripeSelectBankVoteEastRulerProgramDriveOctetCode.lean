import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveDualBank

/-! Eight arbitrary noncommuting instructions on two freely
loadable operands. Each instruction x acts by f' = f XOR x,
g' = g XOR f'. The 26-site program is independent of both
operands. The finite compiler says nothing about a ninth order. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Octet
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def pack (u : Nat) (f g : Bool) := 4*u+2*f.toNat+g.toNat

def works (x : Bool) (u : Nat) := ∀f g : Bool,
  walk (pack u f g) 6=pack (walk u 6) (f ^^ x) (g ^^ (f ^^ x))

def test (p u : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    decide (∀f g : Bool,
      walk (pack u f g) 6=pack (walk u 6) (f ^^ p.testBit 0) (g ^^ (f ^^ p.testBit 0))) &&
    test (p >>> 1) (walk u 6) n

/-- One row per high nibble. Each row contains sixteen
26-bit instruction encodings in increasing low-nibble order. -/
def chart : Nat → Nat
  | 0 => 0xfb1d244d3e89007b8582110100e59c78075b4512920781dc522100246c1e9f2c01fea7c214c5a08df91c09a8e2010783c000003
  | 1 => 0x104971c1d369539e429801c8951f33ab842b1ad1c996ac78353f42c14793744300e4b37007ce861dfec6e04be0c1e0d9b8409055
  | 2 => 0x3cfc42427cd9604da2ac07f1623da02acf132d511b27c83c6db53e09c2c8736891f7b978229cf4213091c742a27027b7441ff77d
  | 3 => 0x91cb444ee195118da481f71863e530c4116e10047b9ac9967b4229aaacf6d33010b049129fb0501003e40fa10c04c817026df35
  | 4 => 0xe501580901ad858cf444bb3e32365978914f963ce7f1c3b50f41e4882c3b95961fd52ac75534e007fde53494b40230ddc3bd323
  | 5 => 0x8a991dcc0b6227e9fb810a79c044a46e258c4e1f1bfac07106d26c2c6d01f2304b187e132ef0c1d96dac109f3f0e1a0c43a55f5
  | 6 => 0x11220ac4c882d03b89acf5e89500991712f79f53db6fc808668622510c426a08903d2ba44b81231d64ff002051d0731978225d55
  | 7 => 0xe991ac1390ce023847800419503f82ac8612931fc2ba4725c933966638759e1074a5fb894495504ab5e52d951d109bcbc70eb68
  | 8 => 0x1244aacf7d3c31e863c84d91301fa8cf84f2896471e159c3800d098e0ac01c7fd23d98643ef49608293dc1ee18d0846978048895
  | 9 => 0x1311aac4bf69504cc5e003d2f3735246cfda12201211ac88dd08082faac07765a72e3a4838977d3ac309801debb0fbf3a411912c
  | 10 => 0x247fead0a4ef52439c2d2b9c8d0705e05d4b1f304bd32112f7d51f905e4127d1d757229804a54e4bab424277a100232fc84d75f5
  | 11 => 0x1eeeac854a7438df9ac74444e4762770439f0710e23204bc774038a744125e890082a49d5ca8d1da14ac211308402e7c807b38d
  | 12 => 0x3a7e3e492ff0746b86493a6de31da83a43a1bed3de342c76f93509fa9703b53c31e5dddc0920e81c6d605025ffd09288bc092e35
  | 13 => 0xfcb84514b77407101709a5c9c03fb5e5e5901d22dce04ed22553ed291c24479c11e9b1c1ce3054dcb1ac1fbcc5081be7c09c69c
  | 14 => 0xe4c758ff629c1df78580469223a434ac94840d076d600244d9c2189bb89cb5891ed6520093a3526bfbac39722c0f6f320070796
  | _ => 0x1c071189008182c0807450f804ac94dc100268d2025d0741f6e1240e239621dd7287748bb00e5b1c088f25042a3ac127250

def compile (p : Nat) := (chart (p/16) >>> (26*(p%16))) % (2^26)

theorem size (p : Nat) : compile p<2^26 := Nat.mod_lt _ (by decide)

theorem checked (p : Fin 256) : test p.val (compile p.val) 8=true := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Octet
