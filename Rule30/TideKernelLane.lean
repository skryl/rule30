import Rule30.TideKernel
import Rule30.FlareTidepoolCone

/-! Packed calculation on the stationary half-line. Low bit first,
a lane records the entire row beginning at source site six. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Queue.Flare
open Rule30.TideKernel
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
variable {x : Row} {t u n v d : Nat}

def Lane (x : Row) (v : Nat) := ∀i : Nat,x (6+↑i)=v.testBit i

def Drives (x : Row) (d : Nat) := ∀u : Nat,run x u 5=Tidepool.drive (d+u)

theorem Lane.forward (h : Lane x v) :
    Lane (Rule30.step x) (cycleBit v (x 5).toNat) := by
  intro i
  change Rule30.step x (6+↑i)=
    (((v <<< 1) ||| (x 5).toNat) ^^^ (v ||| (v >>> 1))).testBit i
  rw [Rule30.step,localRule,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftRight,
      h,show 6+↑i+1=(6:Int)+↑(1+i:Nat) by omega,h]
  cases i with
  | zero =>
    rw [show (6:Int)+↑(0:Nat)-1=5 by decide]
    cases x 5 <;> rfl
  | succ i =>
    rw [show (6:Int)+↑(i+1:Nat)-1=6+↑i by omega,h]
    have z : (x 5).toNat<2^(i+1) := by
      have : 2^1≤2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
      cases x 5 <;> simp <;> omega
    rw [Nat.testBit_lt_two_pow z,Bool.or_false,decide_eq_true (by omega : i+1≥1)]
    simp

theorem Lane.next (h : Lane (run x t) v) (g : Drives x d) (j : Nat) (l : (d+t)%11=j) :
    Lane (run x (t+1)) (cycleBit v ((Tidepool.low j).testBit 5).toNat) := by
  have q := h.forward
  rw [g,Tidepool.drive,l] at q
  exact q

theorem Lane.ten (h : Lane (run x t) v) (g : Drives x d) (l : (d+t)%11=1) :
    Lane (run x (t+10)) (lastTen v) := by
  have q := h.next g 1 l
  have q := q.next g 2 (by omega)
  have q := q.next g 3 (by omega)
  have q := q.next g 4 (by omega)
  have q := q.next g 5 (by omega)
  have q := q.next g 6 (by omega)
  have q := q.next g 7 (by omega)
  have q := q.next g 8 (by omega)
  have q := q.next g 9 (by omega)
  have q := q.next g 10 (by omega)
  exact q

theorem Lane.blocksAt (h : Lane (run x t) v) (g : Drives x d) (l : (d+t)%11=0) (n : Nat) :
    Lane (run x (t+11*n)) (blocks v n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have q := (ih.next g 0 (by omega)).ten g (by omega)
    rw [show t+11*(n+1)=t+11*n+1+10 by omega,blocks]
    exact q

theorem Lane.endBit (h : Lane (run x t) v) (g : Drives x d) (l : (d+t)%11=0) :
    run x (t+2) 6=score v := by
  have q := (h.next g 0 l).next g 1 (by omega)
  exact q 0

end Rule30.Penta.Match.Tide
