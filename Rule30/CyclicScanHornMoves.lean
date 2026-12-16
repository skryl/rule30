import Rule30.CyclicScanHornEnding
import Rule30.HiddenTileHollyNineSevenBreak

/-! Six four-instruction moves on a stationary nine-phase register. The first command examines the actual packet for phase four. The other three stay physically quiet on all phases. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

inductive Move where | b | a | stay | branch | endGap | loop
  deriving Inhabited, DecidableEq

/-- Complemented input bits occupy sites 5 and 7 at different stages.
Each write switches its designated site and maintains the older one. -/
def register (a b : Bool) : Phase := if a then (if b then 6 else 1) else if b then 0 else 3
def initial (a b : Bool) : Phase := if a then (if b then 1 else 0) else if b then 2 else 7
def middle (a b : Bool) : Phase := if a then (if b then 8 else 2) else if b then 6 else 1
def cycle (d : Bool) : Phase := if d then 0 else 5
def final (a d : Bool) : Phase := if a then cycle d else 4
def waitingFor (a : Bool) : Phase := if a then 1 else 7
def selected (a b : Bool) := if b then waitingFor a else final a false

def aux : Nat → Op
  | 9 => ⟨true,[],[0,2],by decide⟩
  | 11 => ⟨true,[0],[0,0,0],by decide⟩
  | 12 => ⟨true,[0],[2],by decide⟩
  | 18 => ⟨true,[2,0],[],by decide⟩
  | 20 => ⟨false,[],[0,2,0],by decide⟩
  | 22 => ⟨false,[0],[0,2],by decide⟩
  | k => opcode k

def digits : Move → Nat × Nat × Nat
  | .b => (2,6,18)
  | .a => (2,1,18)
  | .stay => (0,8,12)
  | .branch => (2,20,22)
  | .endGap => (20,11,12)
  | .loop => (1,9,4)

def command (m : Move) : Nat → Op
  | 1 => aux (digits m).1
  | 2 => aux (digits m).2.1
  | 3 => aux (digits m).2.2
  | _ => opcode 5

def applyMove (m : Move) (i : Phase) :=
  effect (command m 3) (effect (command m 2) (effect (command m 1) (effect (opcode 5) i)))

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem silent (m : Move) :
    cost (command m 1).pre<5 ∧ cost (command m 2).pre<5 ∧ cost (command m 3).pre<5 := by
  cases m <;> decide +kernel

theorem birth (a b : Bool) :
    applyMove .b (initial a b)=middle a b ∧ applyMove .a (middle a b)=register a b := by
  cases a <;> cases b <;> decide +kernel

theorem kept (a b : Bool) :
    applyMove .stay (register a b)=register a b ∧
    applyMove .branch (register a b)=selected a b := by
  cases a <;> cases b <;> decide +kernel

theorem retention (a : Bool) :
    applyMove .loop (waitingFor a)=waitingFor a ∧
    applyMove .endGap (waitingFor a)=final a false := by
  cases a <;> decide +kernel

theorem continuing (a d : Bool) :
    applyMove .loop (final a d)=final a (!d) ∧
    applyMove .endGap (final a d)=final a (!d) := by
  cases a <;> cases d <;> decide +kernel

end Rule30.CyclicScan.Horn
