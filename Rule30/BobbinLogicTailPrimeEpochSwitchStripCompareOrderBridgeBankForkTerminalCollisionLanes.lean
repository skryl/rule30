import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionReference

/-! Pack the two sampled columns along the leading characteristic.
Time t occupies bit 2t. Each residue class can be checked against
one fixed row of the 16-tick reference. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
open Plan.Packed (ones ones_bit)
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def pattern := ones 120992 / ones 32

def lane (r : Nat) := pattern <<< (2*r)

def sample (k r : Nat) := evolve middle r >>> (482607+k)

def slices (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => slices k n ||| (sample k n &&& lane n)

def stream (k : Nat) := slices k 16

def atTick (z t : Nat) := z.testBit (2*t)

theorem patternBit (k : Nat) (l : k<3781) : pattern.testBit (32*k)=true := by
  have e : pattern=((pattern <<< 32 ||| 1) &&& ones 120992) := by decide +kernel
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have g := congrArg (fun r : Nat => r.testBit (32*(k+1))) e
    simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : 32*(k+1)<120992),
      Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft,
      decide_eq_true (by omega : 32*(k+1)≥32),Bool.true_and,
      show 32*(k+1)-32=32*k by omega,ih (by omega),Bool.true_or] at g
    exact g

theorem included (t : Nat) (l : t<60488) : (lane (t%16)).testBit (2*t)=true := by
  have e := Nat.mod_add_div t 16
  rw [lane,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    show 2*t-2*(t%16)=32*(t/16) by omega,patternBit _ (by omega)]

theorem checked : ∀k : Fin 2,∀r : Fin 16,
    (stream k.val &&& lane r.val)=(sample k.val r.val &&& lane r.val) := by
  decide +kernel

theorem resolve (k t : Nat) (z : k≤1) (l : t<60488) :
    atTick (stream k) t=(evolve middle (t%16)).testBit (front t+k) := by
  have g := congrArg (fun x : Nat => x.testBit (2*t))
    (checked ⟨k,by omega⟩ ⟨t%16,by omega⟩)
  simp only [Nat.testBit_and,included t l,Bool.and_true,sample,Nat.testBit_shiftRight] at g
  rw [atTick,g,show 482607+k+2*t=front t+k by unfold front;omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
