import Rule30.PentaContactFamily

/-! The chosen appointment already discloses emptiness. A receiver
wired to a chosen visit does not solve the unknown-time problem. -/
namespace Rule30.Penta.Contact
open Rotor.Front.Pair.Compass
open Queue
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word line)
open TrackOrigin (board)
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n k : Nat)

def bound :=
  (board c w).P*(4*2^(3*n)+2^(3*n+3)*k)+1

theorem formula :
    Observer.date c p w n k=
      (board c w).P*(launch (3*n) (line p w n)+Retry.alarmDelay (board c w) (3*n) k)+1 := by
  rw [Observer.date,Observer.opened,(Observer.ready ..).1,Nat.mul_add]
  omega

theorem disclosure :
    Observer.date c p w n k≤bound c w n k ↔ line p w n=[] := by
  rw [formula,bound,Nat.add_le_add_iff_right,
      Nat.mul_le_mul_left_iff (show 0<(board c w).P from (board c w).e.positive _),Retry.alarmDelay,←Nat.add_assoc,
      Nat.add_le_add_iff_right]
  cases line p w n with
  | nil =>
    have := Retry.delay_le (board c w) (3*n)
    rw [Queue.vacant]
    exact iff_of_true (by omega) rfl
  | cons b u =>
    have z : 5≤body (b::u)+1 := by rw [body];omega
    have h := Nat.mul_le_mul_left (2^(3*n)) z
    have := Nat.two_pow_pos (3*n)
    rw [Queue.formula]
    exact iff_of_false (by omega) (by simp)

theorem predicted :
    event c p w n k ↔ Observer.date c p w n k≤bound c w n k :=
  (detects ..).trans (disclosure ..).symm

end Rule30.Penta.Contact
