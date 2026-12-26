import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionBoard

/-!
Concatenate 116-column certificates and stop shifts at the boundary of each copy.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Packed

def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Rule30.Plan.Packed.join 116 n (pack f n) (f n)

variable {n i j k a b p q : Nat} {f : Nat → Nat} {c : Bool}

theorem bit (h : j<n) (l : i<116) (f : Nat → Nat) :
    (pack f n).testBit (116*j+i)=(f j).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack]
    by_cases z : j<n
    · exact (Rule30.Plan.Packed.join_left l z).trans (ih z)
    have e : j=n := by omega
    subst j
    exact (Rule30.Plan.Packed.join_right (L:=116) (j:=i) (Nat.le_refl n)).trans
      (by rw [Nat.sub_self,Rule30.Plan.Packed.bit,Nat.mul_zero,Nat.zero_add])

def Slice (j a b : Nat) := ∀i<116,a.testBit (116*j+i)=b.testBit i

def ones (n : Nat) := pack (fun _ => 1) n
def gate (n : Nat) := pack (fun _ => (2^115-1) <<< 1) n
def pad (n q a : Nat) := ((a <<< 1) &&& gate n) ||| q
def signal (n z k : Nat) := (z >>> k) &&& ones n

theorem pad_ok (h : j<n) (r : Slice j p c.toNat) (z : Slice j a b) :
    Slice j (pad n p a) ((b <<< 1) ||| c.toNat) := by
  intro i l
  rw [pad,Nat.testBit_or,Nat.testBit_and,gate,bit h l,Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    Nat.testBit_shiftLeft,r _ l]
  by_cases u : 1≤i
  · rw [decide_eq_true u,decide_eq_true (show 1≤116*j+i by omega),
      decide_eq_true (show i-1<115 by omega),show 116*j+i-1=116*j+(i-1) by omega,
      z _ (by omega)]
    simp
  rw [decide_eq_false u]
  simp

theorem one_ok (h : j<n) : Slice j (ones n) 1 := fun _ l => bit h l _

theorem signal_ok (h : j<n) (k : Nat) (l : k<116) (f : Nat → Nat) :
    Slice j (signal n (pack f n) k) ((f j).testBit k).toNat := by
  intro i p
  rw [signal,Nat.testBit_and,Nat.testBit_shiftRight,one_ok h _ p]
  cases i with
  | zero =>
    rw [show k+(116*j+0)=116*j+k by omega,bit h l]
    cases (f j).testBit k <;> rfl
  | succ i =>
    cases (f j).testBit k <;> simp [Bool.toNat,Nat.testBit_succ]

theorem opposite (h : j<n) (r : Slice j p c.toNat) :
    Slice j (p ^^^ ones n) (!c).toNat := by
  intro i l
  rw [Nat.testBit_xor,r _ l,one_ok h _ l]
  cases c <;> cases i <;> simp [Bool.toNat,Nat.testBit_succ]

end Packed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
