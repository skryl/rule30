import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationSafe

/-!
At the stationary read, the extra site on the west complements
between the two programs. Each complete extra lap toggles it on
both branches. The final 22 prehistory windows cross the joint
between the moving counter and the short plate.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
open LampStop.Octave.Half.Band (Layer)
set_option maxHeartbeats 15000000
set_option maxRecDepth 45000
set_option Elab.async false

inductive Profile
  | enable
  | borrow
  deriving DecidableEq, Repr

def initial : Word := ⟨⟨false,false,true⟩,true⟩
def operand (b : Bool) : Word := ⟨⟨true,false,b⟩,false⟩
def delay : Profile → Nat
  | .enable => 2327
  | .borrow => 1239
def command (p : Profile) (b : Bool) := match p with
  | .enable => if b then Mode.run initial else Mode.block initial
  | .borrow => Mode.run (operand b)
def slot : Profile → Nat
  | .enable => 1
  | .borrow => 8

def wide (p : Profile) (b z : Bool) := 2*(command p b).seed+z.toNat
def endWord (p : Profile) (b z : Bool) :=
  if b then marker+z.toNat else (if p=.enable then 0xd03a4 else 0xd007e)+(!z).toNat
def crossing (p : Profile) (b : Bool) (u : Nat) :=
  2^22*Table.layer (25+u)+(command p b).phase u

theorem enough (p : Profile) : 1239≤delay p := by cases p <;> decide

theorem finish (p : Profile) (b z : Bool) :
    wide p b z<2^23 ∧ Layer free 23 (wide p b z) (delay p)=endWord p b z := by
  cases p <;> cases b <;> cases z <;> decide +kernel

theorem lap (p : Profile) (b z : Bool) :
    Layer free 23 (wide p b z) 4352=wide p b (!z) := by
  cases p <;> cases b <;> cases z <;> decide +kernel

theorem clean (p : Profile) (b : Bool) : ∀q : Fin 22,
    ((crossing p b (delay p-1-q.val)) >>> q.val)%2^23≠marker := by
  cases p <;> cases b <;> decide +kernel

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
