import Rule30.QueueVetoStrideDensity
import Rule30.QueueVetoDualClock

/-! A delay depending on input width alone, below the physical
crossing time for every label in the independent parity experiment. -/
namespace Rule30.QueueVeto.Stride
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open Pulse (Word)
open Frontier

def delay (n : Nat) := (16*n+15-n.log2)/2

theorem allows (w : Word) (b : Bool) {m : Nat} (p : 16*w.length+17≤limit m) :
    16*w.length+18≤2*Dual.lag w b+m := by
  have a := geometry w.length
  have d := distance (Dual.clock w b) (rank w.length) m (by unfold rank;omega)
  rw [Dual.tap,show (Dual.clock w b).d=crown w.length from rfl,a.2.2] at d
  have q := Dual.near w b
  unfold rank at d
  omega

theorem short (w : Word) (b : Bool) (p : w.length≤127) : 8*w.length+7≤Dual.lag w b := by
  have q := allows w b (m:=4) (by rw [show limit 4=2059 by decide];omega)
  omega

theorem uniform (w : Word) (b : Bool) : delay w.length≤Dual.lag w b := by
  have q := allows w b (width w.length)
  unfold delay
  omega

theorem growsDelay (n : Nat) : 7*n+7≤delay n := by
  have p : n.log2≤n := by
    by_cases h : n=0
    · subst n;simp
    exact Nat.le_of_lt ((Nat.log2_lt h).mpr Nat.lt_two_pow_self)
  unfold delay
  omega

end Rule30.QueueVeto.Stride
