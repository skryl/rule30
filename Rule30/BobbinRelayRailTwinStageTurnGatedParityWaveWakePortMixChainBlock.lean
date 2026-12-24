import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainShared

/-!
The physical four-lane strip, an isolating AND and its three-tick return instructions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Block where
  a : Bool
  b : Bool
  c : Bool
  y : Bool
  deriving DecidableEq

def home (b : Bool) : Block := ⟨true,true,false,b⟩

def block (x : Row) (o d : Int) (t : Nat) : Block :=
  ⟨rail x o t d,rail x o t (d+1),rail x o t (d+2),rail x o t (d+3)⟩

def applyPair (b : Block) (q : Pair) : Block :=
  ⟨q.1 ^^ (q.2 || b.a), q.2 ^^ (b.a || b.b),
   b.a ^^ (b.b || b.c), b.b ^^ (b.c || b.y)⟩

theorem nextBlock (x : Row) (o d : Int) (t : Nat) :
    block x o d (t+1)=applyPair (block x o d t) (wire x o d t) := by
  have a := tick x o t (d-2)
  have b := tick x o t (d-1)
  have c := tick x o t (d+1)
  rw [show d-2+2=d by omega,show d-2+1=d-1 by omega] at a
  rw [show d-1+2=d+1 by omega,show d-1+1=d by omega] at b
  rw [show d+1+2=d+3 by omega,show d+1+1=d+2 by omega] at c
  unfold block wire applyPair
  rw [a,b,tick,c]

def prelude4 (b : Block) (r : Bool) :=
  applyPair (applyPair (applyPair (applyPair b (true,false)) (!r,false))
    (true,true)) (false,true)

theorem settle (a c y r : Bool) :
    (prelude4 ⟨a,true,c,y⟩ r).b=true ∧
    applyPair (prelude4 ⟨a,true,c,y⟩ r) (false,false)=home (a && !r) := by
  cases a <;> cases c <;> cases y <;> cases r <;> decide +kernel

/-- One fixed three-tick command for each of the four unary maps. -/
def instruction (f : Bool → Bool) (j : Nat) : Pair :=
  if f false then
    if f true then (j==0,j==1)
    else (false,false)
  else if f true then (j==1,j != 0)
  else (j != 2,false)

theorem execute (f : Bool → Bool) (x : Bool) :
    applyPair (applyPair (applyPair (home x) (instruction f 0)) (instruction f 1))
      (instruction f 2)=home (f x) := by
  cases x <;> cases h : f false <;> cases g : f true <;>
    simp only [instruction,h,g] <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
