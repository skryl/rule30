import Rule30.SuccinctBalanceCheckLink
import Rule30.BobbinRelayRailFifteenGrowthRange

/-! Track a bounded part of a controller after the guaranteed input
history ends. An unknown eastern pair may be supplied at every
tick. Each retained bit is a consequence of the local rule. -/
namespace Rule30.Succinct.Charge.Check
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open Growth (fits safe)
open Growth.Range (readCell pack)
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge

def covers (x : Row) (p : Int) (m : Nat) (s : Growth.Strip) :=
  ∀i : Nat,i<m → fits (readCell s i) (x (p-↑i))=true

def evolve : Growth.Strip → Nat → Growth.Strip
  | s,0 => s
  | s,t+1 => Growth.Range.advance (evolve s t)

variable {x : Row} {p : Int} {n m z : Nat} {s : Growth.Strip}

theorem covers.step (h : covers x p m s) :
    covers (right x 1) p m (Growth.Range.advance s) := by
  intro i e
  rw [advance,start]
  match i with
  | 0 =>
    rw [Growth.Range.opening]
    exact safe _ _ _ _ _ _ rfl rfl (h 0 e)
  | 1 =>
    rw [Growth.Range.second,show p-↑(1:Nat)+1=p-↑(0:Nat) by omega]
    exact safe _ _ _ _ _ _ rfl (h 0 (by omega)) (h 1 e)
  | i+2 =>
    rw [Growth.Range.ordinary,
      show p-↑(i+2:Nat)+1=p-↑(i+1:Nat) by omega,
      show p-↑(i+2:Nat)+2=p-↑i by omega]
    exact safe _ _ _ _ _ _ (h i (by omega)) (h (i+1) (by omega)) (h (i+2) e)

theorem covers.after (h : covers x p m s) (t : Nat) :
    covers (right x t) p m (evolve s t) := by
  induction t with
  | zero => rw [start,evolve];exact h
  | succ t ih => rw [add,evolve];exact ih.step

theorem fromStrip (h : Rings.Strip x n (m+2) z) :
    covers x (-↑n) (m+2) (pack z m) := by
  intro i l
  have e : x (-↑(n+i:Nat))=z.testBit i := h i l
  rw [show (-↑n-↑i:Int)= -↑(n+i:Nat) by omega,e]
  simp [fits,readCell,pack,Nat.testBit_two_pow_sub_one,l]

theorem extract (h : covers x p m s) (t i : Nat) (e : i<m) (b : Bool)
    (f : readCell (evolve s t) i=(b,!b)) :
    right x t (p-↑i)=b := by
  have g := h.after t _ e
  rw [f] at g
  cases b <;> cases z : right x t (p-↑i) <;> rw [z] at g <;> first | rfl | contradiction

end Rule30.Succinct.Charge.Check
