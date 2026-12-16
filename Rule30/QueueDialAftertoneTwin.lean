import Rule30.QueueDialQuadrantResult

/-! A single delay complements the entire report ray and preserves every strictly eastern observation from tick one onward. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

open Quadrant (instant beat point count)


variable (p : CTS.Program) (w : Word) (n d : Nat)

def strides (n d : Nat) := 2^(3*n+1)*(143*d)
def offset := (meter p w).P*strides n d

theorem angular : offset p w n d%143=0 := by
  rw [offset,strides,Nat.mul_left_comm _ 143,Nat.mul_left_comm _ 143]
  omega

theorem delay (odd : d%2=1) : 0<offset p w n d :=
  Nat.mul_pos (meter p w).positive (Nat.mul_pos (Nat.two_pow_pos _) (by omega))

theorem separated (odd : d%2=1) :
    Rightmost ((meter p w).row (strides n d)) (meter p w).x (Bearing.ray p w n) := by
  let q := meter p w
  change Rightmost (q.row (strides n d)) q.x (q.tap (3*n+1))
  rw [strides,←Nat.zero_add (2^(3*n+1)*(143*d))]
  constructor
  · rw [q.stride,q.zero,decide_eq_true (by omega : 143*d%2=1),Bool.xor_true];simp
  intro i l
  rw [q.periodic _ _ _ _ l,q.zero]

theorem twin (odd : d%2=1) (t : Nat) (h : 0<t) :
    Rightmost (frame (bed p w) (t+offset p w n d)) (frame (bed p w) t)
      (Bearing.ray p w n) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 1+s+offset p w n d=1+(offset p w n d+s) by omega,
    Ruler.add,Ruler.add (bed p w) 1,Ruler.add]
  exact Ruler.front (separated p w n d odd) s

theorem residue (a : Nat) (h : a≤3*n+1) (t : Nat) :
    (t+offset p w n d)%(2^a*d)=t%(2^a*d) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
  have r : offset p w n d=(2^a*d)*(143*(meter p w).P*2^k) := by
    rw [offset,strides,e,Nat.pow_add];ac_rfl
  rw [r,Nat.add_mul_mod_self_left]

theorem material {i : Int} (t : Nat) :
    Bearing.angle (i+↑(offset p w n d)) (t+offset p w n d)=Bearing.angle i t := by
  have z := angular p w n d
  unfold Bearing.angle
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
