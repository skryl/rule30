import Rule30.CompassController

/-!
One natural number describes the entire current right word. Its
recurrence and the measured bit use the same fixed integer at every
pass. Both conclusions hold for every finite right input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Ruler
set_option exponentiation.threshold 10000
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def startWord (w : Nat) := body ||| (w <<< 202)
def input (w : Nat) := seed w.testBit
def prepend (s : Nat) := control ||| (s <<< 2634)
def next (s : Nat) := evolve (prepend s) 2634
def bitAt (s : Nat) := (evolve (prepend s) 953).testBit 1977

def word (w : Nat) : Nat → Nat
  | 0 => startWord w
  | k+1 => next (word w k)

variable {x : Row} {s : Nat}

theorem input_ok (w : Nat) : Live (input w) := prepared _

theorem input_pack (w : Nat) : Packed (input w) 0 (startWord w) := by
  intro i
  rw [startWord,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : i<202
  · rw [decide_eq_false (by omega : ¬202≤i),Bool.false_and,Bool.or_false,←rightWord]
    rw [input,clean,seed,seed,if_pos (by omega),if_pos (by omega)]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show body<2^202 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (show 202≤i by omega))),
    Bool.false_or,decide_eq_true (by omega : 202≤i),Bool.true_and,
    input,seed,if_neg (by omega),show (0+(i:Int)-202).toNat=i-202 by omega]

theorem Live.prepend (h : Live x) (p : Packed x 0 s) :
    Packed x (-2634) (Wake.prepend s) := by
  intro i
  rw [Wake.prepend,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases e : i<2634
  · rw [decide_eq_false (by omega : ¬2634≤i),Bool.false_and,Bool.or_false,
        show (-2634:Int)+i= -1-↑(2633-i:Nat) by omega,h.2,wire_bits _ (by omega),
        show 2633-(2633-i)=i by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show control<2^2634 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (show 2634≤i by omega))),
    Bool.false_or,decide_eq_true (by omega : 2634≤i),Bool.true_and,
    show (-2634:Int)+i=0+↑(i-2634:Nat) by omega,p]

theorem packed_step {j : Int} (h : Packed x j s) (t : Nat) :
    Packed (run x t) (j+t) (evolve s t) := by
  intro i
  rw [← h.after t,frame,show j+↑t+i=j+i+t by omega]

theorem full (w n : Nat) : Packed (epoch (input w) n) 0 (word w n) := by
  induction n with
  | zero => exact input_pack w
  | succ n ih =>
    rw [epoch,Nat.mul_succ,run_add]
    exact packed_step (((input_ok w).state n).prepend ih) 2634

theorem physical (h : Live x) (p : Packed x 0 s) : run x 953 296=bitAt s :=
  packed_step (h.prepend p) 953 1977

theorem measure (w n : Nat) :
    run (input w) (2634*n+953) 296=bitAt (word w n) := by
  rw [run_add]
  exact physical ((input_ok w).state n) (full w n)

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
