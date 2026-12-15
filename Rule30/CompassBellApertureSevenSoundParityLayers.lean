import Rule30.CompassBellApertureSevenSoundParityPass

/-! Recover the balanced tape from a stack of arbitrary depth.
The ordinary Layers scan computes its time from the raw input,
using sums over the original appendant entries. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Tower.Sentry.Canal.Latch
open SparseTag (Bits)

def visits (v : Bits) := Parity.Layers.count v
def age (v : Bits) := Parity.Layers.ticks v
def rank (k : Nat) (b : Bool) := ignite (3*k) [b]
def index (d L : Nat) := 4*((4^d*(16*L+12)-(16*L+12))/3)+(24*L+16)

variable (d : Nat) (w : Bits)
open Parity.Layers (stack stride read weight)

theorem factor : stride (stack d (tape w)).length=4^d := by
  induction d with
  | zero => rw [stack,width,stride,dif_neg (by omega)]
  | succ d ih =>
    rw [stack,Parity.Layers.large,stride]
    have a : 0<4*(stack d (tape w)).length ∧ 4*(stack d (tape w)).length%16=0 := by
      rw [Parity.Layers.width,width,Nat.mul_comm (4^d),Nat.add_mul,Nat.mul_assoc 16]
      have t : 0<4^d := Nat.pow_pos (by decide)
      omega
    rw [dif_pos a,show 4*(stack d (tape w)).length/4=(stack d (tape w)).length by omega,
      ih,Nat.pow_succ']

theorem recover : Parity.Layers.read (stack d (tape w))=tape w := by
  apply List.ext_getElem
  · simp only [Parity.Layers.read,List.length_ofFn]
    rw [factor,Parity.Layers.width,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  intro i hi hj
  simp only [Parity.Layers.read,List.getElem_ofFn]
  rw [factor,Parity.Layers.sample,List.getElem?_eq_getElem hj]
  rfl

theorem coarse : Scan.count Parity.prog (tape w)=24*w.length+16 := by
  have a := congrArg CTS.Config.tape (Tower.Sentry.Canal.Latch.Scan.finish Parity.prog (tape w))
  rw [Tower.Sentry.Canal.Latch.Scan.result] at a
  have q := congrArg CTS.Config.tape (generation w).1
  have e : Scan.emitted Parity.prog 0 (tape w)=mid w := a.symm.trans q
  rw [Scan.count,Scan.size,e,generated,width]
  omega

theorem answer : (Scan.outcome Parity.prog (tape w)).tape=[Parity.parity w] := by
  rw [Scan.outcome,coarse]
  exact congrArg CTS.Config.tape (history w).1

theorem expand : visits (raw d w)=4*weight d (tape w)+(24*w.length+16) := by
  rw [visits,Parity.Layers.count,Parity.Layers.prior,raw,recover,coarse]
  rfl

theorem constant : visits (raw d w)=index d w.length := by
  rw [expand,weight,Parity.Layers.width,width]
  rfl

theorem path :
    Parity.Span (Parity.initial (raw d w)) (visits (raw d w))
      (Parity.initial [Parity.parity w]) (weight d (tape w)+(6*w.length+5)) := by
  rw [expand]
  exact Parity.join (Parity.Layers.peel d _) (history w)

theorem headroom : (raw d w).length+4≤visits (raw d w) := by
  have h := (Parity.Layers.accounting d (tape w)).1
  rw [width] at h
  rw [expand,raw]
  omega

theorem small : ignite 0 (raw d w)≤2^(3*visits (raw d w)) := by
  apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range 0 _).2
  apply Nat.pow_le_pow_right (by decide)
  have := headroom d w
  unfold Rotor.Front.Pair.Compass.Queue.limit
  omega

theorem timed :
    ignite 0 (raw d w)+age (raw d w)=rank (visits (raw d w)) (Parity.parity w) := by
  rw [age,Parity.Layers.ticks,raw,recover,Scan.doubleTime,answer]
  have e : 2^(3*Parity.Layers.prior (raw d w))*ignite (3*Scan.count Parity.prog (tape w)) [Parity.parity w]=
      rank (visits (raw d w)) (Parity.parity w) := by
    rw [rank,visits,Parity.Layers.count,raw,recover,formula,formula,Nat.mul_add 3 (Parity.Layers.prior _),
      Nat.pow_add,Nat.mul_assoc]
  unfold raw at e
  rw [e,Nat.add_sub_of_le]
  rw [rank,formula (3*visits _) _]
  exact Nat.le_trans (small d w) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
