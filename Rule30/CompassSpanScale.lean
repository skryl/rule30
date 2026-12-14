import Rule30.CompassRaceStamp
import Rule30.TransitTimedRing

/-!
A leading bit identifies the end of either queue in one measurement.
The measurements below are distances in ordinary cells. They need
no tape length, tap calibration, program clock or end scan.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span
open Pulse (Word)
open CTS (Program)

def leading (w : Nat) := 2^(w-1).log2

theorem dyadic {w k : Nat} (h : 2^k<w) (g : w≤2*2^k) : leading w=2^k := by
  have p := Nat.two_pow_pos k
  have a := (Nat.le_log2 (by omega : w-1≠0)).mpr (show 2^k≤w-1 by omega)
  have b := (Nat.log2_lt (by omega : w-1≠0)).mpr
    (show w-1<2^(k+1) by rw [Nat.pow_succ];omega)
  rw [leading,show (w-1).log2=k by omega]

theorem speed (p : Program) :
    ∃ k : Nat, (Queue.panel p).P=2^k := by
  let n := (Queue.data p).length+2-3
  refine ⟨1+n+4,?_⟩
  change 2*2^n*2^4=_
  rw [Nat.pow_add,Nat.pow_add 2 1 n,Nat.pow_one]

theorem binary (p : Program) (j : Nat) (w : Word) :
    leading (2*((Queue.panel p).P*Queue.launch j w))=
      (Queue.panel p).P*2^(Queue.limit j w) := by
  obtain ⟨k,e⟩ := speed p
  rw [e,←Nat.pow_add]
  apply dyadic
  · rw [Nat.pow_add,Nat.mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (Timed.Binary.half j w) (Nat.two_pow_pos _)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Queue.range ..).2)

theorem hex (j : Nat) (w : Word) :
    leading (64*Ring.launch j w)=512*Ring.scale (j+w.length) := by
  have g := Timed.Hex.tip j w
  have a := Timed.Hex.index j w
  have p := Ring.positive (j+w.length)
  have l := (Nat.le_div_iff_mul_le p).mp (Nat.le_of_eq g.symm)
  have h := (Nat.div_lt_iff_lt_mul p).mp
    (show Timed.Hex.n j w / Ring.scale (j+w.length)<13 by omega)
  rw [show 512*Ring.scale (j+w.length)=2^(9+4*(j+w.length)) by
    rw [Nat.pow_add];rfl]
  apply dyadic <;> rw [Nat.pow_add 2 9,show 2^9=512 by decide] <;>
    unfold Ring.scale at * <;> omega

end Rule30.Rotor.Front.Pair.Compass.Span
