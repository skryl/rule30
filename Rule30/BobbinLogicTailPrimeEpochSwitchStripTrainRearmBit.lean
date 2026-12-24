import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearm

/-! An exact controlled XOR on each old data cell. All other
arguments of the update lie strictly to its east. -/
namespace Rule30.WriteChain.Strip.Head.Train.Rearm

def mask (v : Word) := (flight (value (false::v)) 256).testBit 0

private def Diff (b : Bool) (x y : Nat) :=
  x.testBit 0=(b ^^ y.testBit 0) ∧ ∀j,0<j → x.testBit j=y.testBit j

private theorem diff (b : Bool) (v : Word) :
    Diff b (value (b::v)) (value (false::v)) := by
  constructor
  · rw [exactValue,exactValue];cases b <;> rfl
  intro j l
  rw [exactValue,exactValue]
  cases j with
  | zero => omega
  | succ j => rfl

private theorem advanced {b : Bool} {x y : Nat} (h : Diff b x y) :
    Diff b (Plan.Packed.update 1 x) (Plan.Packed.update 1 y) := by
  constructor
  · rw [Plan.Packed.update,Plan.Packed.update,Nat.testBit_xor,Nat.testBit_xor,
      Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,h.1,h.2 _ (by decide),h.2 _ (by decide)]
    exact Bool.xor_assoc _ _ _
  intro j l
  simp only [Plan.Packed.update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    h.2 j l,h.2 (1+j) (by omega),h.2 (2*1+j) (by omega)]

private theorem through {b : Bool} {x y : Nat} (h : Diff b x y) (t : Nat) :
    Diff b (Packet.evolve x t) (Packet.evolve y t) := by
  induction t generalizing x y with
  | zero => exact h
  | succ t ih => rw [Packet.evolve,Packet.evolve];exact ih (advanced h)

theorem controlled (b : Bool) (v : Word) :
    (Packet.evolve (value (b::v)) 256).testBit 0=(b ^^ mask v) := by
  rw [mask,flight_eq]
  exact (through (diff b v) 256).1

def choice (p : Panel) :=
  if p.enable then
    if p.data then false else if p.pin then !p.carry else p.out
  else
    if p.data then p.acc ^^ (if p.pin then p.out == p.carry else p.out)
    else p.acc == p.pin

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem table : ∀e d q s w t : Bool,
    let p := Panel.mk e d q s w t
    mask p.word=choice p := by decide +kernel

theorem edge (p : Panel) : mask p.word=choice p := by
  cases p
  exact table _ _ _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Rearm
