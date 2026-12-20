import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateEdit

/-!
The branch patterns are checked at all 272 offsets. On a normal
turn the 12-site marker occurs three ticks after the equality bit
exactly on four-bit underflow. It never appears on either other cycle.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
open LampStop.Octave.Half.Band (Layer)
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def Word.dark (w : Word) := w.seed ^^^ 2
def Word.alternate (w : Word) : Word :=
  ⟨w.low.next,(Layer free 22 w.dark 272).testBit 0⟩
def Word.zeroAll (w : Word) := decide (w.value=0)
def Word.initial (b : Bool) : Word := ⟨⟨true,false,true⟩,b⟩

inductive Mode
  | run (w : Word)
  | block (w : Word)
  | hold (b u : Bool)

def Mode.seed : Mode → Nat
  | .run w => w.seed
  | .block w => w.dark
  | .hold b u => (if u then 0x29d130 else 0x29d116)+b.toNat

def Mode.next : Mode → Mode
  | .run w => .run w.next
  | .block w => .block w.alternate
  | .hold b u => .hold b (!u)

def Mode.fires : Mode → Bool
  | .run w => w.zeroAll
  | _ => false

def Mode.phase (s : Mode) := Layer free 22 s.seed

theorem Mode.cycle (s : Mode) :
    s.seed<2^22 ∧ s.phase 272=s.next.seed := by
  cases s with
  | run w => exact ⟨w.spec.1,w.gate.2.2⟩
  | block w => rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> decide +kernel
  | hold b u => cases b <;> cases u <;> decide +kernel

theorem Mode.pattern (s : Mode) :
    ∀i : Fin 272, s.phase i.val%2^12=0x1d1 ↔ i.val=151 ∧ s.fires=true := by
  cases s with
  | run w => rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> decide +kernel
  | block w => rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> decide +kernel
  | hold b u => cases b <;> cases u <;> decide +kernel

theorem Mode.held (b u : Bool) :
    let s := Mode.hold b u
    s.seed.testBit 0=b ∧ (s.phase 148).testBit 1=false := by
  cases b <;> cases u <;> decide +kernel

theorem Word.silent (w : Word) (h : w.low.value=0) :
    w.clear=(Mode.block w).phase 148 := by
  rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> revert h <;> decide +kernel

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
