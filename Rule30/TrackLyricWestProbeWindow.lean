import Rule30.TrackLyricWestProbeCM

/-! A bounded suffix of the recent stationary input suffices at each
visit. The length R = 9 P 8^n / 16 depends on the current end address
n alone. Its start lies strictly after the original launch. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400

def unit (p : CTS.Program) := (Queue.panel p).e.period
def radius (p : CTS.Program) (n : Nat) := 9*unit p*8^n
def large (p : CTS.Program) (w : Word) (k : Nat) :=
  w.length+3≤Empty.tailAt p w k

theorem units (p : CTS.Program) : period p=16*unit p := Nat.mul_comm ..
theorem nonzero (p : CTS.Program) : 0<unit p := (Queue.panel p).e.active

theorem bodyFloor (v : Word) : 4*8^v.length≤7*Queue.body v+4 := by
  induction v with
  | nil => decide
  | cons b v ih => rw [Queue.body,List.length_cons,Nat.pow_succ];omega

theorem floor (k : Nat) (v : Word) : 4*8^(k+v.length)≤7*scale k v := by
  have m := Nat.mul_le_mul_left (8^k) (bodyFloor v)
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm _ 7] at m
  rw [scale,Nat.mul_succ,Nat.pow_add]
  omega

theorem ceiling (k : Nat) (v : Word) : scale k v≤8^(k+v.length) := by
  rw [scale,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (West.size v)

variable {p : CTS.Program} {w v : Word} {k t s n : Nat}

theorem apart (p : CTS.Program) (e : w.length+3≤n) :
    512*Queue.stamp p w≤16*(unit p*8^n)+512 := by
  have d := Nat.mul_le_mul_left (unit p) (Nat.pow_le_pow_right (by decide : 0<8) e)
  rw [Nat.pow_add,show (8:Nat)^3=512 by rfl,←Nat.mul_assoc] at d
  have b := Nat.mul_le_mul_left (unit p) (West.size w)
  rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,←period,units,Nat.mul_assoc]
  omega

theorem inside (o : opening p w k t) (l : large p w k) :
    let R := radius p (Empty.tailAt p w k)
    R<t ∧ t+extent p w≤2*R := by
  let i := Empty.tailAt p w k
  have f := Nat.mul_le_mul_left (unit p) (floor k (line p w k))
  have u := Nat.mul_le_mul_left (unit p) (ceiling k (line p w k))
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 7] at f
  change 4*(unit p*8^i)≤_ at f
  change _≤unit p*8^i at u
  have b := (measured o).1
  rw [units,Nat.mul_assoc 16] at b
  have g : 512*Queue.stamp p w≤16*(unit p*8^i)+512 := apart p l
  have r : 512≤unit p*8^i := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<8) (show 3≤i by unfold large at l;unfold i;omega))
    (Nat.le_mul_of_pos_left _ (nonzero p))
  change radius p i<t ∧ t+extent p w≤2*radius p i
  rw [radius,Nat.mul_assoc,extent]
  omega

theorem grown (l : large p w k) : large p w (k+1) :=
  Nat.le_trans l (lengthNext ..)

theorem opensWide (P v : Word) :
    large (DoubleRelay.Bobbin.Track.Shape.table P) (true::v) 1 := by
  change (true::v).length+3≤1+(HiddenTile.Ivy.Fifo.line _ _ 1).length
  rw [HiddenTile.Ivy.Fifo.tick]
  let z := [false,false,true,false,false,false,false,false,false,false,false,false]
  change (true::v).length+3≤1+(v++z).length
  rw [List.length_cons,List.length_append,show z.length=12 by rfl]
  omega

end Rule30.TrackLyric.West.Probe
