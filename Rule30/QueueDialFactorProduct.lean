import Rule30.QueueDialPortalResult
import Rule30.TrackSyncStride

/-! Each original label selects one of two nearby odd factors. Complementation supplies the other factor without division. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial


def half (k : Nat) := 2^(k+1)
def low (k n : Nat) := 1+2*half k*(n+1)
def high (k n : Nat) := low k n+half k
def product (k n : Nat) : Word → Nat
  | [] => 1
  | b::w => (if b then high k n else low k n)*product k n w

variable (k n : Nat)

theorem shared (w : Word) :
    product k n w*product k n (Portal.mirror w)=(low k n*high k n)^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [product,Portal.mirror,List.map_cons,product,←Portal.mirror,List.length_cons,Nat.pow_succ',
      Nat.mul_mul_mul_comm,ih]
    cases b <;> simp [Nat.mul_comm]

theorem even : half k%2=0 := by rw [half,Nat.pow_succ];omega
theorem positive : 0<half k := Nat.two_pow_pos _

theorem odd (w : Word) : product k n w%2=1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [product,Nat.mul_mod,ih]
    have a := even k
    unfold high low;rw [Nat.mul_assoc 2];split <;> omega

theorem lower (w : Word) : low k n^w.length≤product k n w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [product,List.length_cons,Nat.pow_succ']
    exact Nat.mul_le_mul (by unfold high;split <;> omega) ih

theorem upper (w : Word) : product k n w≤high k n^w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [product,List.length_cons,Nat.pow_succ']
    exact Nat.mul_le_mul (by unfold high;split <;> omega) ih

theorem ratio (i : Nat) (l : i≤n) :
    high k n^i*(2*n+2-i)≤low k n^i*(2*n+2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have z : high k n*(2*n+2-(i+1))≤(2*n+2-i)*low k n := by
      rw [high,Nat.add_mul,Nat.mul_comm _ (low k n),
        show 2*n+2-i=(2*n+2-(i+1))+1 by omega,Nat.mul_succ]
      have a := Nat.mul_le_mul_left (half k) (by omega : 2*n+2-(i+1)≤2*(n+1))
      rw [←Nat.mul_assoc,Nat.mul_comm (half k) 2] at a
      unfold low;omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_right_comm (low k n^i)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ z)
      (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (ih (by omega)))

theorem tight : high k n^n≤2*low k n^n := by
  have y := ratio k n n (Nat.le_refl _)
  apply Nat.le_of_mul_le_mul_right _ (show 0<n+2 by omega)
  rw [Nat.mul_right_comm 2,show n+2=2*n+2-n by omega]
  apply Nat.le_trans y
  rw [Nat.mul_comm _ (low k n^n)]
  exact Nat.mul_le_mul_left _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
