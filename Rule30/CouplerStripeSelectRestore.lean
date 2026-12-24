import Rule30.CouplerStripeSelectMeet

/-! A single period chosen from the unread length restores
every lower cell simultaneously. Neither the data nor the address
is used to calculate the delay. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle west)
open Carrier (Agree)

def blanks : Row := fun _ => false

theorem fixed (t : Nat) : right blanks t=blanks := by
  induction t with
  | zero => rw [Switch.Register.start]
  | succ t ih =>
    funext j
    rw [Switch.Register.advance,ih]
    rfl

theorem extendBlank {x : Row} {i : Int} (h : Shared i x blanks) (m : Nat) :
    Cycle x (i-↑m) (2^m) := by
  have g : Cycle x i 1 := by
    intro j v
    rw [h.after 1 _ v,h j v,fixed]
  have e := g.extend m
  rwa [Nat.one_mul] at e

def noSignal (x : Row) (i : Int) : Row := fun j => if j<i+11 then x j else false

theorem off (x : Row) (i : Int) : Shared (i+11) (noSignal x i) blanks := by
  intro j l
  rw [noSignal,if_neg (by omega)]
  rfl

variable {x : Row} {i : Int} {n : Nat} {r : Record}

theorem Loaded.before (h : Loaded x i n r) :
    Agree (port i n-1) x (noSignal x i) := by
  intro j l
  rw [noSignal]
  split
  · rfl
  let k := (j-i).toNat
  rw [show j=i+↑k by unfold k;omega,h k (by unfold k;unfold port at l;omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width r)
    (Nat.pow_le_pow_right (by decide) (by unfold k;omega)))

theorem Loaded.protect (h : Loaded x i n r) (j : Int) (l : j<i) :
    right x (delay n) j=right (noSignal x i) (delay n) j := by
  rw [west,west]
  exact h.before.after _ _ (by unfold port;omega)

def lengthCode (w : Nat) := 2^(w+5)-1

theorem date (w : Nat) : delay (lengthCode w)=2^(w+11) := by
  have v := Nat.two_pow_pos (w+5)
  rw [delay,lengthCode,Nat.sub_add_cancel (by omega),
    show 64=2^6 by decide,←Nat.pow_add,show 6+(w+5)=w+11 by omega]

theorem Loaded.restore {w : Nat} (h : Loaded x i (lengthCode w) r)
    (j : Int) (l : i-↑w≤j) (u : j<i) : right x (delay (lengthCode w)) j=x j := by
  rw [h.protect _ u,date,(extendBlank (off x i) (w+11)) j (by omega),noSignal,if_pos (by omega)]

end Rule30.WriteChain.Select
