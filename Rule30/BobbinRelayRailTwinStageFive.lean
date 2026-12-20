import Rule30.BobbinRelayRailTwinStageRenewPeriod
import Rule30.BobbinRelayRailPermute

/-!
Five literal states in four adjacent cells. The forward cone checker
allows arbitrary cells east of the entire register, and proves a common
outgoing history independent of the input state for each instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def code : State → Nat
  | 0 => 0x2
  | 1 => 0x5
  | 2 => 0x9
  | 3 => 0xb
  | 4 => 0x1

inductive Op
  | turn
  | tri
  | swap
  | mix
  | branch (b : Bool)
  | choose (b : Bool)
  deriving DecidableEq

def f (a b c d e : State) : State → State
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

def Op.eval : Op → State → State
  | .turn => f 1 2 3 4 0
  | .tri => f 0 3 2 4 1
  | .swap => f 0 1 3 2 4
  | .mix => f 0 1 1 3 4
  | .branch false => id
  | .branch true => f 4 0 0 4 0
  | .choose false => id
  | .choose true => f 4 1 3 2 0

def Op.word : Op → Nat
  | .turn => 0x26f7f
  | .tri => 0x1d39f
  | .swap => 0x18ef0
  | .mix => 0x59f
  | .branch b => 0x570+b.toNat
  | .choose false => 0x56eef0
  | .choose true => 0x57de6e

def Op.width : Op → Nat
  | .turn => 19
  | .tri => 17
  | .swap => 18
  | .mix | .branch _ => 12
  | .choose _ => 24

def Op.past : Op → Trace
  | .turn => digits "2121212121021"
  | .tri => digits "212121212102"
  | .swap => digits "212121212121"
  | .mix | .branch _ => digits "21212121"
  | .choose _ => digits "2121212121212121"

def Op.ticks (o : Op) := o.past.length
def Op.seed (o : Op) (a : State) := code a + 16*o.word
def Op.initial (o : Op) (a : State) := Range.pack (o.seed a) (o.width+2)

def forward (s : Strip) : Nat → Strip
  | 0 => s
  | k+1 => Range.advance (forward s k)

def Op.output (o : Op) (a : State) := forward (o.initial a) o.ticks

theorem packet (o : Op) (a : State) :
    free (o.width+2) (o.initial a) o.past.reverse=true ∧
    ∀ i : Fin 4,Range.readCell (o.output a) (o.width+i.val)=
      ((code (o.eval a)).testBit i.val,!(code (o.eval a)).testBit i.val) := by
  cases o <;> decide +revert +kernel

theorem mask (o : Op) (a : State) :
    (∀ i : Fin 4,(o.seed a).testBit i.val=(code a).testBit i.val) ∧
    (∀ i : Fin o.width,(o.seed a).testBit (4+i.val)=o.word.testBit i.val) := by
  cases o <;> decide +revert +kernel

theorem limits (o : Op) : 8≤o.ticks ∧ o.ticks≤16 ∧ 12≤o.width ∧ o.width≤24 := by
  cases o <;> decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
