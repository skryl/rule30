import Rule30.LampStopBorrowToggleContactOctetDrive

/-!
A two-register run for any remaining pulse count. After eight
applications the control returns and the accumulator flips its high
bit. Sixteen applications restore both in the absence of exhaustion.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8400

def go (q : Data) (s : Acc) : Nat → Data × Acc
  | 0 => (q,s)
  | k+1 => let z := go q s k; (z.1+3,execute z.1 z.2)

theorem sixteen : ∀q : Data,∀s : Acc,
    go q s 8=(q,s+2) ∧ go q s 16=(q,s) := by decide +kernel

theorem split (q : Data) (s : Acc) (k r : Nat) :
    go q s (k+r)=go (go q s k).1 (go q s k).2 r := by
  induction r with
  | zero => simp [go]
  | succ r ih =>
    rw [←Nat.add_assoc,go,ih,go]

theorem cycle (q : Data) (s : Acc) (k : Nat) :
    go q s (k+8)=((go q s k).1,(go q s k).2+2) ∧ go q s (k+16)=go q s k := by
  rw [split q s k 8,split q s k 16]
  exact sixteen _ _

variable {x : Row} {j : Int} {q : Data} {s : Acc} {n k r : Nat} {v : Bool}

private theorem slot (h : Sweep x j) (u : k<128)
    (p : Has (frame x (96*k)) (j-199) 55 (track q s k)) (l : r≤96) :
    Has (frame x (96*k+r)) (j-199) 55 (roll (track q s k) r) := by
  induction r with
  | zero => rw [roll,Nat.add_zero];exact p
  | succ r ih =>
    have w := h (96*k+r) (by omega)
    rw [clock,show (6+(96*k+r))%96=(6+r)%96 by omega] at w
    have g := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-199+↑(55:Nat)=j-144 by omega];exact w)
    have a := Dial.advance (b:=55) g 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at a
    intro m z
    rw [roll,Nat.testBit_mod_two_pow]
    simp only [z,decide_true,Bool.true_and]
    exact a m z

private theorem across (h : Sweep x j) (p : Has x (j-199) 55 (code q s)) (l : k≤128) :
    Has (frame x (96*k)) (j-199) 55 (track q s k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,(aligned q s).1];exact p
  | succ k ih =>
    have g := slot h (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [show 96*k+96=96*(k+1) by omega] at g
    rw [←show roll (track q s k) 96=track q s (k+1) from clocks q s ⟨k,by omega⟩]
    exact g

theorem write (h : Sweep x j) (p : Has x (j-199) 55 (code q s)) :
    Has (frame x 12288) (j-199) 55 (code (q+3) (execute q s)) := by
  have g := across h p (k:=128) (by decide)
  rw [(aligned q s).2] at g
  exact g

theorem scan (h : Timing x j n v) (p : Has x (j-199) 55 (code q s)) (l : k≤n) :
    Has (frame x (12288*k)) (j-199) 55 (code (go q s k).1 (go q s k).2) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,go];exact p
  | succ k ih =>
    have z : Sweep (frame x (12288*k)) j := by
      intro t e
      exact (h.later (i:=k) (by omega)).drive _ (by omega)
    rw [Nat.mul_succ,Ruler.add,go]
    exact write z (ih (by omega))

theorem shows (h : Timing x j n v) (p : Has x (j-199) 55 (code q s)) (l : k≤n) :
    Has (frame x (42+12288*k)) (j-199) 7
      (output (Stride.output true (decide (k=n)) v) (go q s k).1 (go q s k).2) := by
  have g := (scan h p l).append (m:=16) (b:=Parity.phase (decide (k=n)) v)
    (by rw [show j-199+↑(55:Nat)=j-144 by omega];exact h.phase k l)
  obtain ⟨u,w⟩ := receive (decide (k=n)) v (go q s k).1 (go q s k).2
  have a := (clip g 14 (Nat.lt_of_lt_of_le (by decide : 0<7) u)).replace u w
  rw [←Ruler.add,show 12288*k+3*14=42+12288*k by omega] at a
  exact a

theorem seen (h : At x j (128*n) v) (p : Has (frame x 102) (j-199) 55 (code q s))
    (l : k≤n) : Has (frame x (144+12288*k)) (j-199) 7
      (output (Stride.output true (decide (k=n)) v) (go q s k).1 (go q s k).2) := by
  have z := shows (start h) p l
  rw [←Ruler.add,show 102+(42+12288*k)=144+12288*k by omega] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Pair
