import Rule30.SuccinctTernaryMeterSeries

/-!
A finite blank-tail launch for the active receiver. Arithmetic runs
on its actual prefix and the following command reads the physical
count. Truncation beyond the used rays leaves every stage intact.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter.Feedback
open Weight (State)

def rays (j : Nat) (v : List Bool) := 36+195134*j+205176*v.length
def time (j : Nat) (v : List Bool) := 12+12*cost j+145000*v.length

def origin (s : Stream) (j : Nat) (v : List Bool) :=
  prepare s j (series v Switch.zero)

def seed (s : Stream) (j : Nat) (v : List Bool) :=
  Rec.concat (origin s j v) (rays j v) Switch.zero

def board (s : Stream) (j : Nat) (v : List Bool) := RingScan.row (seed s j v)

def finalState (s : Stream) (j : Nat) (v : List Bool) :=
  result v (hits s j) (Ternary.state (incoming s j))

variable (s : Stream) (j : Nat) (v : List Bool)

theorem blank (p : Int) (h : 0<p ∨ p≤ -↑(rays j v)) : board s j v p=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [seed,Rec.concat,if_neg (by omega)]
  rfl

theorem continued (u w : List Bool) :
    State (steps (seed s j (u++w)) (time j u)) (rays j u) (finalState s j u).1
      (finalState s j u).2 := by
  have a : ∀(v : List Bool) (y : Tape),series (v++w) y=series v (series w y) := by
    intro v y
    induction v with
    | nil => rfl
    | cons b v ih => rw [List.cons_append,series,ih,series]
  obtain ⟨h,d⟩ := handoff s j (series (u++w) Switch.zero)
  rw [a u] at d
  rw [a u] at h
  have r := (many u (by omega) h d).1
  rw [←steps_add,←a] at r
  apply Meter.transfer (by omega) r
  apply Machine.Fixed.tickSame
  intro i l
  rw [seed,Rec.concat,if_pos (by unfold rays;rw [List.length_append];omega)]
  rfl

theorem finished :
    State (steps (seed s j v) (time j v)) (rays j v) (finalState s j v).1
      (finalState s j v).2 := by
  simpa using continued s j v []

theorem signal {x : Tape} {n : Nat} (i : Nat) (b : Bool)
    (h : Mark x (n+1) (pattern (Ternary.state (marker i b)))) :
    steps x 3 n=take i b := by
  unfold marker at h
  cases e : take i b
  · rw [e] at h
    exact Field.extract h 3 (q:=.warm) rfl
  · rw [e] at h
    exact Field.extract h 3 (q:=.hot) rfl

theorem observe (u w : List Bool) (k : Nat) (z : Carry)
    (f : (pattern (finalState s j u).2)[k]?=some z) :
    let t := time j u+12*(finalState s j u).1+k
    let n := rays j u-1
    Rule30.run (board s j (u++w)) t (↑t-↑n)=z.bit := by
  have m := (continued s j u w).marker
  have e : rays j u=rays j u-1+1 := by unfold rays;omega
  rw [e] at m
  have a := Field.extract m k f
  rw [←steps_add,←steps_add,←RingScan.run_eq] at a
  simpa only [board,atTime,Cascade.frame,Int.zero_add,Nat.add_assoc] using a

end Meter.Feedback
end Rule30.Succinct.Ternary
