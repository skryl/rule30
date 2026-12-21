import Rule30.TrackSpoolSpindlePortalPair

/-!
A 38-ray header issues alternating OR and NAND instructions.
The target written at tick three is still precisely that bit at
tick fifteen when it is used as the next instruction's operand.
The fourth storage cell can be arbitrary and reads these results.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence

structure State where
  useOr : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def result (s : State) :=
  s.c ^^ (if s.useOr then s.a || s.b else !(s.a && s.b))

def side (s : State) :=
  s.d ^^ (if s.useOr then (!s.b) ^^ ((s.a ^^ s.b) && s.c)
    else !((!s.b) && (s.a ^^ s.c)))

def next (s : State) : State :=
  ⟨!s.useOr,s.a ^^ (!s.useOr),s.b ^^ (s.a ^^ s.useOr),result s,side s⟩

def states (s : State) : Nat → State
  | 0 => s
  | t+1 => next (states s t)

def head (u : Bool) := if u then 0x2c601851e0 else 0x123eb851e0
def word (s : State) := head s.useOr + 6*2^38 + s.a.toNat*2^41 +
  s.b.toNat*2^42 + s.c.toNat*2^43 + s.d.toNat*2^44

def early := pulse.drop 12
def late := pulse.take 12
def after (s : State) := Repeat.manyBits early (word s)
def changed (s : State) := after s ^^^ 2^43
def other (s : State) : State :=
  {next s with c := !(result s),d := side s ^^ ((!s.useOr) && (!s.a))}

theorem table (s : State) :
    (word s).testBit 37=s.useOr ∧ (word s).testBit 41=s.a ∧
    (word s).testBit 42=s.b ∧ (word s).testBit 43=s.c ∧ (word s).testBit 44=s.d ∧
    (after s).testBit 43=result s ∧
    Repeat.manyBits pulse (word s)%2^45=word (next s) ∧
    Repeat.manyBits late (changed s)%2^45=word (other s) := by
  rcases s with ⟨u,a,b,c,d⟩
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem pair (s : State) : (next (next s)).d=
    (s.d ^^ (if s.useOr then s.a && s.b else !(s.a && s.b))) ∧
    (next (other s)).d=((next (next s)).d ^^ (s.a ^^ s.b)) ∧
    (next (other s)).c=(!(next (next s)).c) := by
  rcases s with ⟨u,a,b,c,d⟩
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem period (s : State) : states s 8=s := by
  rcases s with ⟨u,a,b,c,d⟩
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
