import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelayStream

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All outputs are actual Rule 30 sites, with the same times and offsets for
every input. The finite version simply clips the infinite supply after a
chosen number of input pairs.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder.Stream
open Adder Pair.Trio.Logic

def carry (p : Input) (c : Bool) : Nat → Bool
  | 0 => c
  | j+1 => carryBit (p j).1 (p j).2 (carry p c j)

def digit (p : Input) (c : Bool) (j : Nat) := sum (p j).1 (p j).2 (carry p c j)
def tape (p : Input) (c : Bool) := Machine.Fixed.supply 0 c (supply p 0)
def limited (p : Input) (c : Bool) (m : Nat) :=
  Rec.concat (Machine.Fixed.supply 0 c (feed p 0 m empty)) (16+189*m) empty
def cell (x : Tape) (i r : Nat) :=
  let t := 120*i+10
  Rule30.run (RingScan.row x) t (↑t-↑(16+189*i+r : Nat))

theorem continued (p : Input) (c : Bool) (i : Nat) :
    let y := steps (tape p c) (120*i)
    let r := 16+189*i
    Mark y r (register (carry p c i)) ∧ drop y r=supply p i := by
  dsimp only
  induction i with
  | zero =>
    obtain ⟨h,d⟩ := Machine.Fixed.start 0 c (supply p 0)
    exact ⟨h.mark,d⟩
  | succ i ih =>
    obtain ⟨h,d⟩ := ih
    rw [unfolds] at d
    have m := RelayAdder.run h d
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,steps_add,carry]
    exact m.2.2

theorem sites (p : Input) (c : Bool) (i : Nat) (e : ∀j<16+189*(i+1),x j=tape p c j) :
    cell x i 6=digit p c i ∧ cell x i 8=carry p c (i+1) := by
  have g (r : Nat) (l : r≤8) :
      cell x i r=steps (steps (tape p c) (120*i)) 10 (16+189*i+r) := by
    rw [←steps_add]
    refine Eq.trans ?_ (Machine.Fixed.tickSame e _ _ (by omega))
    simpa only [cell,RingScan.atTime,Cascade.frame,Int.zero_add] using
      congrFun (run_eq x (120*i+10)) (16+189*i+r)
  obtain ⟨h,d⟩ := continued p c i
  rw [unfolds] at d
  obtain ⟨a,b,_⟩ := RelayAdder.run h d
  exact ⟨(g 6 (by decide)).trans a,(g 8 (by decide)).trans b⟩

theorem infinite (p : Input) (c : Bool) (i : Nat) :
    cell (tape p c) i 6=digit p c i ∧ cell (tape p c) i 8=carry p c (i+1) :=
  sites p c i (fun _ _ => rfl)

theorem clipped (p : Input) (c : Bool) (i m : Nat) (l : i<m) :
    cell (limited p c m) i 6=digit p c i ∧ cell (limited p c m) i 8=carry p c (i+1) := by
  apply sites
  intro j h
  rw [limited,Rec.concat,if_pos (by omega)]
  change Rec.concat _ 16 _ _=Rec.concat _ 16 _ _
  by_cases e : j<16
  · rw [Rec.concat,Rec.concat,if_pos e,if_pos e]
  rw [Rec.concat,Rec.concat,if_neg e,if_neg e]
  exact (steady p 0 m empty _ (by omega)).symm

theorem finite (p : Input) (c : Bool) (m : Nat) (z : Int) (l : z≤ -↑(16+189*m : Nat) ∨ 0<z) :
    RingScan.row (limited p c m) z=false := by
  rw [RingScan.row]
  split
  · rfl
  rw [limited,Rec.concat,if_neg (by omega)];rfl

theorem onlyOne (p : Input) (i : Nat) :
    tape p true i=(tape p false i ^^ decide (i=9)) := by
  by_cases g : i<16
  · have e : ∀j : Fin 16, (Field.head true).testBit j.val=
        ((Field.head false).testBit j.val ^^ decide (j.val=9)) := by decide +kernel
    change Rec.concat _ 16 _ _=(Rec.concat _ 16 _ _ ^^ _)
    rw [Rec.concat,Rec.concat,if_pos g,if_pos g]
    exact e ⟨i,g⟩
  change Rec.concat _ 16 _ _=(Rec.concat _ 16 _ _ ^^ _)
  rw [Rec.concat,Rec.concat,if_neg g,if_neg g]
  simp [show i≠9 by omega]

end RelayAdder.Stream

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
