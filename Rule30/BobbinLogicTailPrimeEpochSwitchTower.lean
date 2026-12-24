import Rule30.BobbinLogicTailPrimeEpochSwitchSigned
import Rule30.BobbinLogicTailPrimeEpochSwitchChain

/-!
The signed pair is the first stage of an unbounded chain. At every
stage all lower raw sites return, the control complements, and the
next two physical sites in the hierarchy supply the following gate.
The addresses can depend on the initial finite patch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open EpochCycle (Digits)

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def bank (s : Tape) (R : Nat → Nat) (i t : Nat) := visit false s (stage t) (R i)

structure Tower (s : Tape) (d : Nat) (R : Nat → Nat) : Prop where
  start : read s=initial false
  low : R 0=7
  high : R 1=9
  grows : ∀i,R i<R (i+1)
  bound : ∀i,R i≤d+24576*2^(4+i)
  level : ∀i,Digit false s (4+i) (R i)

variable {s : Tape} {d m n k : Nat} {R : Nat → Nat}

theorem Digit.unique (a : Digit false s k m) (b : Digit false s k n) : m=n := by
  have lo : ¬m<n := fun l => a.2 (b.1 _ l)
  have hi : ¬n<m := fun l => b.2 (a.1 _ l)
  omega

theorem tower (a : read s=initial false) (e : Edge s d) : ∃R,Tower s d R := by
  obtain ⟨R,l,g,p⟩ := hierarchy e false
  exact ⟨fun i => R (4+i),a,(p 4).unique (eighth a),(p 5).unique (tenth a),
    fun i => g (4+i),fun i => l (4+i),fun i => p (4+i)⟩

theorem Tower.order (h : Tower s d R) (a : m≤n) : R m≤R n := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (h.grows _))

theorem Tower.digits (h : Tower s d R) : Digits (bank s R) := by
  intro i t
  rw [bank,bank,stage,Nat.mul_add,←Nat.add_assoc,show 16*2^i=2^(4+i) by rw [Nat.pow_add]]
  exact ((h.level i).during _).2

theorem Tower.live (h : Tower s d R) : Chain.Live (bank s R) := Chain.live h.digits

def atGate (s : Tape) (t i : Nat) := visit false s (stage (t+Chain.delay i))

theorem Tower.gate (h : Tower s d R) (t i : Nat) :
    time (stage (t+Chain.delay (i+1)))=time (stage (t+Chain.delay i))+196608*2^i ∧
    Same (R i) (atGate s t (i+1)) (atGate s t i) ∧
    atGate s t (i+1) (R i)≠atGate s t i (R i) := by
  constructor
  · unfold time stage
    rw [Chain.gap]
    omega
  unfold atGate
  rw [show stage (t+Chain.delay (i+1))=stage (t+Chain.delay i)+2^(4+i) by
    unfold stage
    rw [Chain.gap,Nat.pow_add]
    omega]
  exact (h.level i).during _

/-- At rank zero the sign is the independently installed direction
    bit. The later signs can depend on earlier controls. -/
theorem Tower.first (h : Tower s d R) (t : Nat) :
    let x := Chain.view (bank s R) 0 t
    let y := Chain.view (bank s R) 1 t
    x 0=atGate s t 0 7 ∧ x 1=atGate s t 0 9 ∧
    y 0=(x 1 ^^ (x 0 ^^ s 8)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b⟩ := signed h.start t
  have e := congrArg Prod.snd (b.trans a)
  dsimp only [Chain.view,bank,atGate]
  rw [show 0+0=0 by decide,show 0+1=1 by decide,h.low,h.high]
  rw [show Chain.delay 1=1 by decide,show Chain.delay 0=0 by decide,Nat.add_zero]
  refine ⟨rfl,rfl,?_⟩
  simpa only [pair,count,visit] using e

theorem blank_tower : ∃d R,Tower (input false empty) d R := by
  obtain ⟨d,e⟩ := blank false
  exact ⟨d,tower (installed false empty) e⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
