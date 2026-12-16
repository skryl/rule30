import Rule30.PentaChorusUniversal

/-! The public alarm dates increase strictly, even if we vary the
retry number monotonically. The private appointment still discloses
the answer. Its quotient contains the head bit. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass
open Queue (launch skip limit data panel body)
open Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackOrigin (board)
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n r : Nat)

theorem longer {m k : Nat} (a : m<k) :
    horizon c p n r m<horizon c p n r k := by
  rw [horizon,horizon]
  apply Nat.add_lt_add_right
  have b : scale c m<scale c k := by
    unfold scale
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
      (show 2^(m+1)<2^(m+1+1) by rw [Nat.pow_succ 2 (m+1)];have := Nat.two_pow_pos (m+1); omega)
      (Nat.pow_le_pow_right (by decide) (by omega)))
      ((panel c).e.positive _)
  have l : size p n m ≤ size p n k := Nat.pow_le_pow_right (by decide) (by omega)
  have f : 0<size p n m := Nat.two_pow_pos _
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b (by omega))
    (Nat.mul_le_mul_left _ (by omega))

theorem increasing (j : Nat) {r s : Nat} (l : r≤s) :
    deadline (time j r)<deadline (time (j+1) s) := by
  have u := Pulse.tick_grows j
  have g := longer Pulse.source Pulse.source (Pulse.tick j) r (Nat.succ_lt_succ u)
  have h := mono Pulse.source Pulse.source (Pulse.tick j) r (Pulse.tick (j+1)+1)
    (Nat.le_of_lt u) l
  change deadline (horizon Pulse.source Pulse.source (Pulse.tick j) r (Pulse.tick j+1)) <
    deadline (horizon Pulse.source Pulse.source (Pulse.tick (j+1)) s (Pulse.tick (j+1)+1))
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_right (Nat.lt_of_lt_of_le g h) 1) (by decide)) 28

def decode (t : Nat) := ((t-1)/((board c w).P*2^(3*n)))%8

theorem privateDate :
    tick c p w n r false=(board c w).P*2^(3*n)*
      (body (line p w n)+4+8*copy c p w n r false)+1 := by
  rw [tick,offset,start,(Observer.ready ..).1,Queue.formula,skip, Nat.mul_assoc,
    Nat.mul_add (2^(3*n)),Nat.mul_add (2^(3*n)),Nat.pow_add 2 _ 3,Nat.pow_succ]
  simp only [Bool.false_eq_true,if_false,Nat.mul_one,Nat.mul_assoc]
  congr 2
  rw [Nat.mul_add,show 2^3=8 by decide]
  omega

theorem decoded :
    decode c w n (tick c p w n r false)=(body (line p w n)+4)%8 := by
  have g : 0<(board c w).P*2^(3*n) :=
    Nat.mul_pos ((board c w).e.positive _) (Nat.two_pow_pos _)
  rw [decode,privateDate,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ g]
  omega

theorem disclosure :
    decode c w n (tick c p w n r false)=2 ↔ (line p w n).head?=some true := by
  rw [decoded]
  cases line p w n with
  | nil => decide
  | cons b u => cases b <;> simp [body] <;> omega

theorem empty :
    decode c w n (tick c p w n r false)=4 ↔ line p w n=[] := by
  rw [decoded]
  cases line p w n with
  | nil => decide
  | cons b u => cases b <;> simp [body] <;> omega

end Rule30.Penta.Chorus
