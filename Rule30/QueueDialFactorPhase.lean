import Rule30.QueueDialFactorProduct

/-! The neutral factor is one modulo two tap strides. The other factor changes just the tap phase at a fixed appointment. -/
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


variable (k n : Nat)

theorem binary (b : Bool) :
    (if b then high k n else low k n)=1+half k*(2*(n+1)+b.toNat) := by
  rw [Nat.mul_add (half k),←Nat.mul_assoc (half k),Nat.mul_comm (half k) 2]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,
    ↓reduceIte,high,low,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega

theorem remainder (w : Word) :
    ∃q,product k n w=1+half k*q ∧ q%2=(vote w).toNat := by
  induction w with
  | nil => exact ⟨0,by simp [product],rfl⟩
  | cons b w ih =>
    obtain ⟨q,d,r⟩ := ih
    refine ⟨q+(2*(n+1)+b.toNat)*product k n w,?_,?_⟩
    · rw [product,binary,Nat.add_mul,Nat.one_mul,Nat.mul_add (half k) q,
        ←Nat.mul_assoc (half k) _ (product k n w),←Nat.add_assoc]
      rw [←d]
    rw [ForwardLoom.Bobbin.Dispatch.parity,Nat.add_mod,r,Nat.mul_mod,odd]
    cases b <;> cases vote w <;> simp [Nat.mul_add] <;> omega

def cycles (k H : Nat) := 2*half k*H-1

theorem full {H : Nat} (l : 0<H) : cycles k H+1=2*half k*H := by
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by decide) (positive _)) l)

theorem phase {H : Nat} (l : 0<H) (w : Word) :
    ∃q,1+product k n w*cycles k H=half k*q ∧ q%2=(vote w).toNat := by
  obtain ⟨t,d,e⟩ := remainder k n w
  have u : 1+product k n w*cycles k H+half k*t=half k*(2*(product k n w*H)) := by
    rw [Nat.add_comm 1,Nat.add_assoc,←d,←Nat.mul_succ,show (cycles k H).succ=2*half k*H from full k l]
    ac_rfl
  have a : t≤2*(product k n w*H) := Nat.le_of_mul_le_mul_left (by rw [←u];omega) (positive k)
  refine ⟨2*(product k n w*H)-t,?_,by omega⟩
  rw [Nat.mul_sub,←u,Nat.add_sub_cancel]

theorem weighted (q r : Nat) (o : r%2=1) : (r*q)%2=q%2 := by
  rw [Nat.mul_mod,o,Nat.one_mul,Nat.mod_mod]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
