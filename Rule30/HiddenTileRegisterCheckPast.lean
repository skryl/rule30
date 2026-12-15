import Rule30.HiddenTileRegisterWrite

/-! All eight lower controls. For each of the 162 ticks through
the write, a disagreement in the first eleven detector bits rules
out an early report. -/
namespace Rule30.HiddenTile.Register
open Sweep (Across previous)

def packed : Bool → Bool → Bool → Nat
  | false, false, false => 0x2000000000000000000000000000000000000068dfffffa8d
  | false, false, true => 0x2fffffffffffffffffffffffffffffffffffffa8dfffffa8d
  | false, true, false => 0x37ffffffffffffffffffffffffffffffffffffa8dfffffa8d
  | false, true, true => 0x3fffffffffffffffffffffffffffffffffffffa8dfffffa8d
  | true, false, false => 0x68dfffffa8d
  | true, false, true => 0xfffffffffffffffffffffffffffffffffffffa8dfffffa8d
  | true, true, false => 0x17ffffffffffffffffffffffffffffffffffffa8dfffffa8d
  | true, true, true => 0x1fffffffffffffffffffffffffffffffffffffa8dfffffa8d

def start : Bool → Bool → Bool → Nat
  | false, false, false => 0x365a093b02c19c5422285d80d0b2cff1979af6af22f0e7f01
  | false, false, true => 0x3d60c270ace88103b28374e61f44aad32eb49243b27d7bca6
  | false, true, false => 0x2d3bdf0102a0b77ecb1bddf9208e8054ed0cff9112de5c9cd
  | false, true, true => 0x2636928b8810f055075523778a0e18e388df7751ad956c525
  | true, false, false => 0xd1e4f15ba338fbd2465d4963ef27338eda37ea11946eb0d6
  | true, false, true => 0x1582ca12ac0313c90c09f57fe8c0e84c516afb0938d76fea
  | true, true, false => 0x1c3ef9b2e2b7ae296946d9c74067ebbb4a137bff8e26b1ed9
  | true, true, true => 0x1022804bc220763a706cb857475a44eb352f3c6a23a52dcf5

def close (n p : Nat) := p%2^194+2^194*(drive (27-n%17)%4)
def veto (n p : Nat) := ¬∀ i : Fin 11, p.testBit (n+i.val)=mark.testBit i.val
instance (n p : Nat) : Decidable (veto n p) := by unfold veto;infer_instance

def check (goal : Nat) : Nat → Nat → Bool
  | 0, p => decide (p%2^194=goal ∧ veto 0 p)
  | n+1, p =>
    let q := close (n+1) p
    decide (q%2^194=p%2^194 ∧ (q >>> 194)%4=drive (27-(n+1)%17)%4 ∧ veto (n+1) p) &&
      check goal n (tick q)

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
theorem checked : ∀ b c d, check (packed b c d) 161 (start b c d)=true := by decide +kernel

theorem goal : ∀ b c d, ∀ i : Fin 194,
    tape b c d (-↑i.val-1)=(packed b c d).testBit (194-i.val-1) := by decide +kernel

end Rule30.HiddenTile.Register
