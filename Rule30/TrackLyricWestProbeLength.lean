import Rule30.TrackLyricWestProbeStretchCM

/-! On a live command, changing a high to a low changes the duration
of the next interval, even when the high writes nothing. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

def periodOf (p : CTS.Program) (k n : Nat) (a : Bool) :=
  let z := Queue.production p (3*k) a
  period p*(Queue.skip (3*k) a+8^n*Queue.body z)+period p*shift (k+1) (n+z.length)-
    period p*shift k n

variable {p : CTS.Program} {k n j h : Nat} {a b : Bool} {w v : Word}

theorem reported (l : large p w k) (z : w≠[]) (g : line p w k≠[])
    (e : h=Queue.body w+1+scale k (line p w k)) (a : Bool) :
    duration p h a=periodOf p k (Empty.tailAt p w k) a := by
  have b : Empty.width h=Empty.tailAt p w k :=
    field e z (by unfold large Empty.tailAt at l;omega) g
  rw [duration,gap,b,decoded e,periodOf]

theorem riseMore (j k n : Nat) : shift (k+1) n≤shift (k+1) (n+j) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem highLow (p : CTS.Program) (k n : Nat) (l : k<n) :
    periodOf p k n true≠periodOf p k n false := by
  let z := Queue.production p (3*k) true
  have a := Nat.mul_le_mul_left (period p) (rise k (Nat.le_refl n))
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at a
  have g := Nat.mul_le_mul_left (period p) (riseMore z.length k n)
  have c : Queue.skip (3*k) false=3*8^k := by
    rw [Queue.skip,if_neg (by decide),Nat.pow_succ,Nat.pow_mul,show (2:Nat)^3=8 by rfl]
    omega
  have d : Queue.skip (3*k) true=8^k := by rw [Queue.skip,if_pos rfl,Nat.pow_mul]
  rw [periodOf,periodOf,c,d,show Queue.production p (3*k) false=[] by rfl,
    Queue.body,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  change period p*(8^k+8^n*Queue.body z)+period p*shift (k+1) (n+z.length)-
    period p*shift k n≠_
  simp only [Nat.add_zero]
  cases e : z with
  | nil =>
    have u := Nat.mul_pos (positive p) (Nat.pow_pos (n:=k) (by decide : 0<8))
    rw [List.length_nil,Queue.body,Nat.mul_zero,Nat.add_zero,Nat.add_zero,Nat.mul_left_comm _ 3]
    simp only [Nat.add_zero]
    omega
  | cons b v =>
    have o := Nat.pow_le_pow_right (by decide : 0<8) (show k+1≤n from l)
    rw [Nat.pow_succ] at o
    have m := Nat.le_mul_of_pos_right (8^n) (show 0<Queue.body (b::v) by rw [Queue.body];omega)
    have y := Nat.mul_lt_mul_of_pos_left (show 3*8^k<8^k+8^n*Queue.body (b::v) by
      have := Nat.pow_pos (n:=k) (by decide : 0<8);omega) (positive p)
    rw [e] at g
    omega

theorem unequal (p : CTS.Program) (k n : Nat) (h : k<n) (e : a≠b) :
    periodOf p k n a≠periodOf p k n b := by
  cases a <;> cases b <;> first | contradiction | exact highLow p k n h |
    exact Ne.symm (highLow p k n h)

end Rule30.TrackLyric.West.Probe.Stretch
