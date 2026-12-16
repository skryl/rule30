import Rule30.CopperUnique
import Rule30.WatchHeadCanalEdge
import Rule30.CompassQueueBinaryPath

/-! A single contact with a literal 100 program header. The initial
input bit and the head of the second command share a single moving
ray. The standby state leaves the same site-zero word absent at every
future tick. -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Fast (Top)
open Packet (Has)
open Watched.Control.Motion.Vault (Ray.walk)

def inputBit (b : Bool) := if b then 16 else 17
def data (b : Bool) := 2^30*inputBit b+Coupler.stock
def plate (b : Bool) := lay 0 4 (data b)
def cells (b : Bool) := 2*data b+1
def alarm (x : Row) := Has x 0 9 0x1b6

variable (b : Bool)

theorem alarmHit {x : Row} (h : alarm x) : hit x 0 :=
  ⟨(h 0 (by decide)).symm,(h 1 (by decide)).symm⟩

theorem prepared : Coupler.Panel (plate b) 0 := by
  refine ⟨Tower.Sentry.Canal.lower _ _ _,?_⟩
  intro i l
  rw [plate,Tower.Sentry.Canal.upper,data,Nat.testBit_two_pow_mul_add _ (by decide : Coupler.stock<2^30),if_pos l]

theorem polarity : plate b 31=(!b) := by
  rw [show (31:Int)=0+1+↑(30:Nat) from rfl,plate,Tower.Sentry.Canal.upper]
  cases b <;> decide +kernel

theorem atTop : Top (plate b) 0 (cells b) := by
  intro i
  cases i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,(prepared b).1.current]
    cases b <;> decide +kernel
  | succ i =>
    rw [show (0:Int)+↑(i+1:Nat)=0+1+↑i by omega,plate,Tower.Sentry.Canal.upper]
    have z : cells b>>>1=data b := by cases b <;> decide +kernel
    rw [←z,Nat.testBit_shiftRight,show i+1=1+i by omega]

theorem blank (i : Int) (h : 35<i) : plate b i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=0+↑j := ⟨i.toNat,by omega⟩
  rw [atTop]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show cells b<2^36 by cases b <;> decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem historyTop : Top (plate false) 30 (Ray.walk 0x3d 1) := by
  exact (atTop false).higher 30

theorem switched (i : Int) :
    plate true i=(if i=31 then false else plate false i) := by
  by_cases k : i≤0
  · simp only [plate,lay,if_pos k,if_neg (show i≠31 by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=0+1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [plate,Tower.Sentry.Canal.upper,plate,Tower.Sentry.Canal.upper]
  have q : data true=data false ^^^ 2^30 := by decide +kernel
  rw [q,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases m : j=30
  · rw [m];decide +kernel
  simp [show ¬30=j by omega,show (0:Int)+1+↑j≠31 by omega,show (1:Int)+↑j≠31 by omega]

end Rule30.Copper.Pad
