import Rule30.ForwardLoomCapsuleGrow
import Rule30.ForwardLoomCapsulePulse

/-! A literal contact on six consecutive fixed sites. On the
positive orbit they first go high together exactly when the
complete two-bit appendant is first parsed at address three. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk hop_bit)

def high (x : Row) (n : Nat) := ∀ i : Fin 6,x (face n+↑i.val)=true
def contact (n : Nat) (v : Bool) (t : Nat) := high (run (board n v) t) n
def heading (v : Bool) := if v then 0x11f5701b74 else 0x10f5701b74

variable (n : Nat) (v : Bool) {t i : Nat}

theorem blank (t : Nat) (h : 37≤i) : (walk (heading v) t).testBit i=false := by
  induction t generalizing i with
  | zero =>
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show heading v<2^37 by cases v <;> decide) (Nat.pow_le_pow_right (by decide) h))
  | succ t ih => rw [walk,hop_bit,ih h,ih (by omega),ih (by omega)];rfl

theorem fixedSite (l : t≤866) (j : Nat) :
    run (board n v) t (face n+↑j)=(walk (heading v) t).testBit (886-t+j) := by
  have h := (upper n v).run t (886-t+j)
  rw [frame,show base n+↑(886-t+j:Nat)+↑t=face n+↑j by unfold base face pin;omega] at h
  exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem lastCells : ∀ b : Bool,∀ j : Fin 17,
    (∀i : Fin 6,(walk (heading b) (850+j.val)).testBit (886-(850+j.val)+i.val)=true) ↔
    b=true ∧ 850+j.val=866 := by decide +kernel

theorem fresh (u : t≤866) : contact n v t ↔ v=true ∧ t=866 := by
  by_cases a : t<850
  · apply iff_of_false _ (by omega)
    intro h
    have g := h ⟨0,by decide⟩
    rw [fixedSite n v u,blank v _ (by omega)] at g
    contradiction
  have h := lastCells v ⟨t-850,by omega⟩
  dsimp only at h
  rw [show 850+(t-850)=t by omega] at h
  simp only [contact,high,fixedSite n v u]
  exact h

theorem appendTime (l : t≤433) :
    contact n true (2*t) ↔ (reader n true).parse (frame (board n true) (2*t)) 3 packet=true := by
  rw [fresh n true (by omega),firstAppend n t l]
  simp;omega

end Rule30.ForwardLoom.Capsule
