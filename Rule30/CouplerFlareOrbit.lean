import Rule30.CouplerFlareResult

/-! A packed causal cone for the column at site 2, including
optional changes at explicitly specified ticks. -/
namespace Rule30.Coupler.FlareMark.Repeat
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


def periodBits : Nat := 0x1cdcca43cbe710b5bcb4841f4627477be478
def blocks : Nat → Nat
  | 0 => bits true
  | j+1 => periodBits ||| (blocks j <<< 143)

theorem extend (j : Nat) : Top (board 0 true) (9-143*↑j) (blocks j) := by
  have w : ∀ i : Fin 143, bit (47+↑i.val)=periodBits.testBit i.val := by decide +kernel
  have v : periodBits<2^143 := by decide
  induction j with
  | zero => exact top 0 true
  | succ j ih =>
    intro i
    rw [blocks,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases u : i<143
    · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,
        (ready 0 true).1 _ (by unfold site;omega),
        Flare.same (j:=47+↑i) (by unfold site;omega)]
      exact w ⟨i,u⟩
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v (Nat.pow_le_pow_right (by decide)
        (show 143≤i by omega))),Bool.false_or,decide_eq_true (by omega),Bool.true_and,
        show (9:Int)-143*↑(j+1:Nat)+↑i=9-143*↑j+↑(i-143:Nat) by omega]
    exact ih _

def edge (t : Nat) : Int := -16722+↑t
def modify (m t : Nat) (y : Row) : Row :=
  fun i => y i ^^ m.testBit (i-edge t).toNat

def history (m : Nat → Nat) : Nat → Row
  | 0 => board 0 true
  | t+1 => modify (m (t+1)) (t+1) (Rule30.step (history m t))

def save (w z i t : Nat) := w ||| (((z>>>i) &&& 1) <<< t)

def gather (m : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,_,w => w
  | i+1,z,w => gather m i (Ray.hop z ^^^ m (16725-i)) (save w z i (16724-i))

def samples (m : Nat → Nat) := gather m 16725 (blocks 117) 0

theorem observe (w z i t j : Nat) :
    (save w z i t).testBit j=(w.testBit j || (decide (j=t) && z.testBit i)) := by
  rw [save,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    show 1=(2:Nat)^0 by decide,Nat.testBit_two_pow]
  by_cases e : j=t
  · subst j
    simp
  by_cases l : j<t
  · rw [decide_eq_false (by omega),Bool.false_and,decide_eq_false e,Bool.false_and]
  rw [decide_eq_false (show 0≠j-t by omega),Bool.and_false,Bool.and_false,
    decide_eq_false e,Bool.false_and]

theorem shifted (m : Nat → Nat) (t z : Nat) (h : Top (history m t) (edge t) z) :
    Top (history m (t+1)) (edge (t+1)) (Ray.hop z ^^^ m (t+1)) := by
  intro i
  have v : Rule30.step (history m t) (edge t+↑i+1)=(Ray.hop z).testBit i := h.run 1 i
  rw [history,modify,Nat.testBit_xor,show (edge (t+1)+↑i-edge (t+1)).toNat=i by omega,
     show edge (t+1)+↑i=edge t+↑i+1 by unfold edge;omega,v]

end Rule30.Coupler.FlareMark.Repeat
