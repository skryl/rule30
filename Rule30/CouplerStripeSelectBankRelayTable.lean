import Rule30.CouplerStripeSelectBankRelayMode
import Rule30.CouplerStripeBankClockLaw

/-! Six temporal words. The finite certificate checks all transitions
of three taps and three marker flags over a full 32-step return.
A separate proof synchronizes actual cells with these words. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Rule30.WriteChain.Bank.ClockLoad (Three tick)

abbrev State := Three × Three

def number (a : Three) := a.1.toNat+2*a.2.1.toNat+4*a.2.2.toNat

def bits (n : Nat) : State :=
  (((0xf0f0f0f0:Nat).testBit n,(0xb946b946:Nat).testBit n,(0x1f5be0a4:Nat).testBit n),
   ((0xaaaaaaaa:Nat).testBit n,(0x14141414:Nat).testBit n,(0x4a114a11:Nat).testBit n))

def sampleAt (v : Three) (n : Nat) := bits ((4*number v+n)%32)

def flip (m a b : Bool) := !m && !(a ^^ b)

def move (phase : Nat) (a : State) : State :=
  let b := tick phase a.1
  (b,flip a.2.1 a.1.1 b.1,
    flip a.2.2.1 a.1.2.1 b.2.1,flip a.2.2.2 a.1.2.2 b.2.2)

theorem starting (v : Three) : (sampleAt v 0).1=v := by
  rcases v with ⟨a,b,c⟩
  decide +revert +kernel

theorem changeTable : ∀k : Fin 32,
    bits ((k.val+1)%32)=move (k.val%4) (bits k.val) := by
  decide +kernel

theorem sampleStep (v : Three) (k : Nat) :
    sampleAt v (k+1)=move (k%4) (sampleAt v k) := by
  have g := changeTable ⟨(4*number v+k)%32,by omega⟩
  dsimp only at g
  rw [sampleAt,sampleAt,
    show (4*number v+(k+1))%32=((4*number v+k)%32+1)%32 by omega,g,
    show (4*number v+k)%32%4=k%4 by omega]

theorem sampleCycle (v : Three) (k r : Nat) : sampleAt v (k+32*r)=sampleAt v k := by
  rw [sampleAt,sampleAt,show (4*number v+(k+32*r))%32=(4*number v+k)%32 by omega]

end Rule30.WriteChain.Select.Bank.Relay
