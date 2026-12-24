import Rule30.CouplerStripeBankHolding
import Rule30.CouplerStripeBankPacket

/-! Two independent addresses east of the register. Their minimum chooses the visit and their order chooses the write. No measurement of elapsed time is required. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def program (w a b : Nat) := Dock.code Dock.pair (2^w) (a+1) (b+1)
def setup (w a b : Nat) (y : Row) := join (program w a b) y
def alarm (w a b : Nat) := visit w (min a b+1)-1

theorem positive (w : Nat) : 0<period w := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem stamp (w a b : Nat) : alarm w a b+1=visit w (min a b+1) := by
  have l := positive w
  unfold alarm visit
  rw [Nat.mul_succ];omega

theorem index (w a b : Nat) :
    Relay.index (2^w*(a+1)) (2^w*(b+1))=2^w*(min a b+1)+1 := by
  unfold Relay.index
  by_cases e : a≤b
  · rw [Nat.min_eq_left e,Nat.min_eq_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ e))]
  rw [Nat.min_eq_right (by omega : b≤a),
    Nat.min_eq_right (Nat.mul_le_mul_left _ (by omega : b+1≤a+1))]

theorem compare (w a b : Nat) :
    Duplex.order (2^w*(a+1)) (2^w*(b+1))=Duplex.order a b := by
  have e (a b : Nat) : decide (2^w*(a+1)≤2^w*(b+1))=decide (a≤b) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)),
      fun h => Nat.mul_le_mul_left _ (Nat.succ_le_succ h)⟩
  rw [Duplex.order,Duplex.order,e,e]

theorem fire (w a b : Nat) (y : Row) :
    Pulse (setup w a b y) (alarm w a b) (Duplex.order a b) := by
  obtain ⟨h,g⟩ := (Dock.inputs Dock.pair (2^w) (a+1) (b+1)).arrival
  rw [compare] at g
  rw [←g]
  apply pulse y rfl h
  rw [index,date]
  have c := stamp w a b
  rw [visit,period,Nat.mul_assoc] at c
  omega

theorem ends (w a b : Nat) (y : Row) :
    Tail (setup w a b y) Stripe.blank
      ↑(Dock.edge 0 (2^w*max (a+1) (b+1)+2)) :=
  support (Dock.above _ _ _ _) y

end Rule30.WriteChain.Bank
