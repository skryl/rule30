import Rule30.CompassSetStep
import Rule30.CompassWatch

/-!
Every tenth tick the signal has advanced by nine rays. At each
intermediate tick the two cells immediately before the uncertain
region are known. These are the only inputs to the set update.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases
open Ruler
open Center.Reverse (short)
open Center.Reverse renaming word → grab
open Port.Wake.Write (sameCone)

def edge : Nat → Nat
  | 0 => 12 | 1 => 11 | 2 => 10 | 3 => 8 | 4 => 8 | 5 => 6
  | 6 => 6 | 7 => 4 | 8 => 4 | 9 => 2 | _ => 3

def pin : Nat → Nat
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2
  | 6 => 1 | 7 => 2 | 8 => 1 | _ => 3

def drift (i : Nat) := edge (i+1)+2-edge i

def stage (s w : Nat) : Nat → Nat
  | 0 => s
  | i+1 => step (stage s w i) w (pin i) (drift i)

def header (z : Nat) := 2^14*z+9043

variable {x : Row} {j : Int} {s w k : Nat}

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem lengths (t : Fin 10) :
    2*t.val+edge t.val+2≤22 ∧ edge t.val≤edge (t.val+1)+2 := by decide +revert +kernel

private theorem pins (t : Fin 10) (z : Fin 256) :
    ((evolve (header z.val) t.val >>> edge t.val) &&& 3)=pin t.val := by
  decide +revert +kernel

theorem inputs (h : Fits x j 14 9043) (m : Nat) :
    Fits x j (14+m) (header (grab x (j+14) m)) := by
  intro i hi
  rw [header,Nat.testBit_two_pow_mul_add _ (show 9043<2^14 by decide)]
  split
  · exact h _ (by omega)
  rw [Center.word_bit _ _ (by omega),show j+14+↑(i-14:Nat)=j+i by omega]

theorem edge_word (h : Fits x j 14 9043) (lt : k<10) :
    grab (frame x k) (j+edge k) 2=pin k := by
  let z : Fin 256 := ⟨grab x (j+14) 8,short _ _ 8⟩
  have a := pins ⟨k,lt⟩ z
  have b := lengths ⟨k,lt⟩
  change ((evolve (header z.val) k >>> edge k) &&& 3)=pin k at a
  change 2*k+edge k+2≤22 ∧ _ at b
  rw [←a]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (3:Nat)=2^2-1 by decide,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases u : i<2
  · rw [Center.word_bit _ _ u,decide_eq_true u,Bool.and_true,Nat.testBit_shiftRight,
      show j+edge k+i=j+↑(edge k+i:Nat) by omega,sameCone (inputs h 8) (by omega)]
  rw [decide_eq_false u,Bool.and_false,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem Mem.stage (h : Fits x j 14 9043) (v : Mem s (grab x (j+14) w)) (le : k≤10) :
    Mem (Cases.stage s w k) (grab (frame x k) (j+edge k+2) w) := by
  induction k with
  | zero =>
    rw [origin,show j+edge 0+2=j+14 by change j+12+2=j+14;omega]
    exact v
  | succ k ih =>
    have e := (ih (by omega)).step (edge_word h (by omega)) (drift k)
    have b := (lengths ⟨k,by omega⟩).2
    change edge k≤edge (k+1)+2 at b
    rw [←add,show j+edge k+↑(drift k)=j+edge (k+1)+2 by unfold drift;omega] at e
    exact e

theorem Mem.hop (h : Fits x j 14 9043) (v : Mem s (grab x (j+14) w)) :
    Mem (Cases.hop s w) (grab (frame x 10) (j+5) w) := by
  have e := v.stage h (show 10≤10 by decide)
  rw [show j+edge 10+2=j+5 by change j+3+2=j+5;omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Cases
