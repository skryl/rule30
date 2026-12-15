import Rule30.CouplerPlate
import Rule30.WatchHeadCanalRepetitionClock

/-! An active-low contact. A row is ready independently of its
contact value and of all sites to the east. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def stock : Nat := 0x1810d0c7

def Panel (x : Row) (b : Int) := Lower x b 4 ∧ Has x (b+1) 30 stock

def key (v : Bool) := stock+2^30*v.toNat

def install (b : Int) (v : Bool) := lay b 4 (key v)

variable {x y : Row} {b : Int}

theorem panel (b : Int) (v : Bool) : Panel (install b v) b := by
  refine ⟨lower b 4 (key v),?_⟩
  intro i l
  rw [install,upper,key,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : stock<2^30),if_pos l]

theorem contact (b : Int) (v : Bool) : install b v (b+31)=v := by
  rw [install,show b+31=b+1+↑(30:Nat) by omega,upper]
  cases v <;> decide

theorem Panel.free (h : Panel x b) (u : ∀ i<b+31, y i=x i) : Panel y b := by
  constructor
  · intro i
    rw [u _ (by omega),h.1]
  intro i l
  rw [u _ (by omega),h.2 _ l]

theorem Panel.input (h : Panel x b) {v : Bool} (e : x (b+31)=v) :
    Has x (b+1) 31 (key v) := by
  intro i l
  rw [key,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : stock<2^30)]
  split
  · exact h.2 _ (by omega)
  rw [show i=30 by omega,show b+1+↑(30:Nat)=b+31 by omega,e]
  cases v <;> decide

theorem Panel.fire (h : Panel x b) (a : x (b+31)=false) :
    trace x b 4 72 ∧ Pulse (run x 72) b := by
  have z := verified h.1 (show lowerBit.holds x b from ⟨12,by decide,h.input a⟩) sendPath
  exact ⟨z.1,z.1.2.phase (by decide),z.2⟩

set_option maxRecDepth 4096 in
theorem Panel.block (h : Panel x b) (a : x (b+31)=true) :
    Off x b ∧ Locked (run x 42) b 46 :=
  closed h.1 (show upperBit.holds x b from ⟨44,by decide,h.input a⟩) lockPath

theorem Panel.send (h : Panel x b) (a : x (b+31)=false) (n : Nat) :
    First x (b-41*↑n) (72+129*n) ∧ Pulse (run x (72+129*n)) (b-41*↑n) :=
  deliver (h.fire a).1 (h.fire a).2 n

end Rule30.Coupler
