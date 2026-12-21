import Rule30.BobbinLogicTailPrimeEpochTurnGate
import Rule30.BobbinLogicTailPrimeEpochLayers

/-!
The order gate and the growing register occupy the very same row.
The higher-cell period proof applies to nonempty finite tapes such
as both Boolean input words of the gate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

variable {s x : Tape} {d m n w k i j p : Nat} {b c : Bool}

def current (b : Bool) (w i : Nat) := (number b w i).testBit

theorem during (b : Bool) (w i j t : Nat) :
    Same n (register (board b w.testBit) (48*i+t))
      (register (board b w.testBit) (48*j+t)) ↔
      Same n (current b w i) (current b w j) := by
  rw [after,after,carry]
  rfl

theorem read (b : Bool) (w i : Nat) :
    register (board b w.testBit) (48*i)=current b w i := by
  rw [register,series,(input _ _).2,stock,Rec.tail]
  rfl

def Exact (b : Bool) (w m p : Nat) :=
  ∀i j, Same m (current b w i) (current b w j) ↔ i%p=j%p

def HalfPeriod (b : Bool) (w n p : Nat) :=
  ∀t, let a := register (board b w.testBit) t
      let z := register (board b w.testBit) (48*p+t)
      Same n a z ∧ a n≠z n


theorem reset (b : Bool) (s : Tape) : Layers.Rest (stock b s) 17 4 := by
  change Same 17 (Grid.Revisit.Visit.Three.western (Ruler.frame (board b s) 48)) (stock b s)
  rw [two,(input _ _).2]
  intro j l
  rw [stock,stock,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem dial (b : Bool) (e : Edge w.testBit d) (k : Nat) :
    ∃n≤d+96*2^k, HalfPeriod b w n (2^k) ∧ Exact b w (n+1) (2^(k+1)) := by
  obtain ⟨n,l,h,g⟩ := Layers.dial (reset b w.testBit) (by decide)
    (d:=d) (by rw [stock,Rec.tail];exact e) k
  refine ⟨n,l,h,?_⟩
  intro i j
  rw [←read,←read]
  exact g i j

theorem levels (b c : Bool) (k : Nat) :
    let w := seed c false
    ∃n≤3+96*2^k, HalfPeriod b w n (2^k) ∧
      ∀t i j, Same (n+1) (register (board b w.testBit) (48*i+t))
          (register (board b w.testBit) (48*j+t)) ↔
        i%2^(k+1)=j%2^(k+1) := by
  have e : Edge (seed c false).testBit 3 := by
    refine ⟨by cases c <;> rfl,?_⟩
    intro j l
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by cases c <;> decide : seed c false<2^4)
      (Nat.pow_le_pow_right (by decide) (by omega : 4≤j)))
  obtain ⟨n,l,h,g⟩ := dial b e k
  exact ⟨n,l,h,fun _ _ _ => (during _ _ _ _ _).trans (g _ _)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Turn
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
