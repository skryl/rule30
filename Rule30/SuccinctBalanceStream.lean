import Rule30.SuccinctBalanceDouble
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadNext

/-! A single stationary first event identifies the start of a stream
of physical NORs on two arbitrary compact inputs. After the chosen
address, the read position advances by one on each subsequent visit.
The tails carry fixed data. The output does not become an instruction
for the next visit in this construction. -/
namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product
open Balance
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local irreducible] Rule30.run

def board (v u : Word) (a : List Bool) :=
  raw (pad v (address a)) (pad u (address a)) (address a)

theorem addressAt (v : Word) (a : List Bool) (j : Nat) :
    (pad v (address a)).bit (count (address a).expand+j)=v.bit (value a+j) := by
  have h : (Word.zeros (26*(address a).width)).width=26*(address a).width := by
    simp [Word.zeros,Word.width]
  rw [pad,Word.bit,Word.lookup,h,count,Word.length,weighted,if_neg (by omega),
    show 26*(address a).width+value a+j-26*(address a).width=value a+j by omega]
  rfl

theorem firstAt (v u : Word) (a : List Bool) (b : Bool) (t : Nat) :
    Tile.first (board v u a b) t ↔ b=true ∧
      t=1025+29332*(26*(2^a.length-1)+value a) := by
  have h := width a
  rw [board,exactRow,Quad.exactly,Quad.whenZero,count,Word.length,weighted,
    show (address a).width=2^a.length-1 by omega]

theorem silent (v u : Word) (a : List Bool) (t : Nat) :
    ¬detector.fires (run (board v u a false) t) := by
  rw [board,exactRow,detects]
  exact Quad.blank _ _ _

variable {v u : Word} {a : List Bool} {b : Bool} {t : Nat}

theorem stream (h : Tile.first (board v u a b) t) (j : Nat) :
    let x := board v u a b
    let s := t+21618*j
    let d := (7714:Int)*j
    let r := !(v.bit (value a+j) || u.bit (value a+j))
    run x (s+8127) (-3309-d)=r ∧
    run x (s+10780) (-4355-d)=r ∧
    run x (s+14090) (-5442-d)=r := by
  rw [board,exactRow] at h ⊢
  simpa only [pair,addressAt,Quad.nor] using Quad.stream h j

theorem signal (h : Tile.first (board v u a b) t) :
    Quad.signal (run (board v u a b) (t+10780)) ↔
      v.bit (value a)=false ∧ u.bit (value a)=false := by
  rw [board,exactRow] at h ⊢
  have z := (Quad.output h).2.2.2.2.1
  simp only [pair,index,weighted,Quad.nor] at z
  rw [z]
  cases v.bit (value a) <;> cases u.bit (value a) <;> decide

end Rule30.Succinct.Charge.Double
