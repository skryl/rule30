import Rule30.LampStopBorrowToggleContactOctetCheck

/-!
One active Q12 pulse supplies arbitrarily many iterations. Every
iteration consists of 128 ordinary 96-tick idle intervals followed
by a five-cell observation. The final pulse switches the release
cell unless the input requests a silent ending.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8400

def runReg (b d : Bool) (q : Data) : Nat → Data
  | 0 => q
  | k+1 => advance b d (runReg b d q k)

structure Timing (x : Row) (j : Int) (n : Nat) (v : Bool) : Prop where
  drive : ∀t,t<12288*n → Has (frame x t) (j-144) 2 (clock (6+t))
  phase : ∀k,k≤n → Has (frame x (12288*k)) (j-144) 16 (Parity.phase (decide (k=n)) v)

def Sweep (x : Row) (j : Int) :=
  ∀t,t<12288 → Has (frame x t) (j-144) 2 (clock (6+t))

variable {x y : Row} {j : Int} {b d v : Bool} {q : Data} {n k r i : Nat}

theorem Sweep.go (h : Sweep x j) (u : k<128)
    (p : Has (frame x (96*k)) (j-197) 53 (track b d q k)) (l : r≤96) :
    Has (frame x (96*k+r)) (j-197) 53 (roll (track b d q k) r) := by
  induction r with
  | zero => rw [roll,Nat.add_zero];exact p
  | succ r ih =>
    have w := h (96*k+r) (by omega)
    rw [clock,show (6+(96*k+r))%96=(6+r)%96 by omega] at w
    have g := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-197+↑(53:Nat)=j-144 by omega];exact w)
    have a := Dial.advance (b:=53) g 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at a
    intro m z
    rw [roll,Nat.testBit_mod_two_pow]
    simp only [z,decide_true,Bool.true_and]
    exact a m z

theorem Sweep.roam (h : Sweep x j) (p : Has x (j-197) 53 (code b d q)) (l : k≤128) :
    Has (frame x (96*k)) (j-197) 53 (track b d q k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,(aligned b d q).1];exact p
  | succ k ih =>
    have g := h.go (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [show 96*k+96=96*(k+1) by omega] at g
    rw [←show roll (track b d q k) 96=track b d q (k+1) from clocks b d q ⟨k,by omega⟩]
    exact g

theorem Sweep.write (h : Sweep x j) (p : Has x (j-197) 53 (code b d q)) :
    Has (frame x 12288) (j-197) 53 (code b d (advance b d q)) := by
  have g := h.roam p (k:=128) (by decide)
  rw [(aligned b d q).2] at g
  exact g

theorem start (h : At x j (128*n) v) : Timing (frame x 102) j n v := by
  constructor
  · intro t l
    rw [←Ruler.add]
    have a := h.drive (k:=102+t) (by unfold poll;omega)
    rw [clock,show (102+t)%96=(6+t)%96 by omega] at a
    exact a
  intro k e
  rw [←Ruler.add,show 102+12288*k=poll (128*k) by unfold poll;omega,Parity.phase]
  split
  · rename_i a
    rw [decide_eq_true_eq] at a
    rw [a]
    exact h.output
  rename_i a
  rw [decide_eq_true_eq] at a
  exact h.before (by omega)

theorem Timing.write (h : Timing x j n v) (p : Has x (j-197) 53 (code b d q)) (l : k≤n) :
    Has (frame x (12288*k)) (j-197) 53 (code b d (runReg b d q k)) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,runReg];exact p
  | succ k ih =>
    have z : Sweep (frame x (12288*k)) j := by
      intro t e
      rw [←Ruler.add]
      have a := h.drive (12288*k+t) (by omega)
      rw [clock,show (6+(12288*k+t))%96=(6+t)%96 by omega] at a
      exact a
    rw [Nat.mul_succ,Ruler.add,runReg]
    exact z.write (ih (by omega))

theorem Timing.shows (h : Timing x j n v) (p : Has x (j-197) 53 (code b d q)) (l : k≤n) :
    Has (frame x (42+12288*k)) (j-197) 5
      (output (Stride.output b (decide (k=n)) v) d (runReg b d q k)) := by
  have g := (h.write p l).append (m:=16) (b:=Parity.phase (decide (k=n)) v)
    (by rw [show j-197+↑(53:Nat)=j-144 by omega];exact h.phase k l)
  obtain ⟨u,w⟩ := receive b d (decide (k=n)) v (runReg b d q k)
  have a := (clip g 14 (Nat.lt_of_lt_of_le (by decide : 0<5) u)).replace u w
  rw [←Ruler.add,show 12288*k+3*14=42+12288*k by omega] at a
  exact a

theorem seen (h : At x j (128*n) v) (p : Has (frame x 102) (j-197) 53 (code b d q))
    (l : k≤n) : Has (frame x (144+12288*k)) (j-197) 5
      (output (Stride.output b (decide (k=n)) v) d (runReg b d q k)) := by
  have z := (start h).shows p l
  rw [←Ruler.add,show 102+(42+12288*k)=144+12288*k by omega] at z
  exact z

theorem sum (q : Data) (k : Nat) :
    (runReg true true q k).val=(q.val+3*k)%8 := by
  induction k with
  | zero => rw [runReg]; omega
  | succ k ih =>
    rw [runReg]
    change ((runReg true true q k).val+3)%8=_
    omega

theorem addThree (q : Data) (k : Nat) : runReg true true q k=q+3*⟨k%8,by omega⟩ := by
  apply Fin.ext
  rw [sum,Fin.val_add,Fin.val_mul]
  change _=(q.val+(3*(k%8))%8)%8
  omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
