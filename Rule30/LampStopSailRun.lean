import Rule30.LampStopSailProject

/-! The first two passes and both later configurations are all
single-row observations. They precede the fixed alarm, including
its earliest possible hit on the positive inputs. -/
namespace Rule30.LampStop.Sail
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def calendar (l e : Nat) := if e≤2 then Shuttle.age e else atTime l (e-3)
def decode (x : Row) (l n e : Nat) :=
  if e≤2 then Shuttle.projection x (width l n) l e else project x l n (e-3) (decide (e=4))

theorem shown {n : Nat} (a : 1≤n) (bs : Word) (e : Nat) (h : e≤4) :
    decode (run ((code n).row bs) (calendar bs.length e)) bs.length n e=
      iterateSource CTS.next (Shuttle.source bs) (Code.elapsed (Shuttle.source bs) e) := by
  rw [decode,calendar,Code.source]
  by_cases v : e≤2
  · rw [if_pos v,if_pos v]
    exact Shuttle.early _ (mounted _ _) e v
  rw [if_neg v,if_neg v,epoch (by omega),show 3+(decide (e=4)).toNat=e by
    rcases show e=3 ∨ e=4 by omega with rfl|rfl <;> decide]

theorem increasing (l e : Nat) (h : e<4) : calendar l e<calendar l (e+1) := by
  rcases show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega with rfl|rfl|rfl|rfl
  · exact show 0<10 by decide
  · exact show 10<60 by decide
  · exact (window l 0).1
  exact ordered l 0

theorem before {n : Nat} (a : 1≤n) (l : Nat) : calendar l 4<date l n := by
  have q : half l 1≤half l n := Nat.mul_le_mul_right _ (Nat.add_le_add_right a 1)
  change atTime l 1<_
  unfold atTime ticks date width checkpoint;omega

theorem silent {n : Nat} (a : 1≤n) (bs : Word) (t : Nat) (h : t≤calendar bs.length 4) :
    ¬pulse.fires (run ((code n).row bs) t) := by
  have g := before a bs.length
  rw [train];intro v;have := v.1;omega

theorem joint (bs : Word) :
    let x := (code 1).row bs
    (∀e≤4,decode (run x (calendar bs.length e)) bs.length 1 e=
      iterateSource CTS.next (Shuttle.source bs) (Code.elapsed (Shuttle.source bs) e)) ∧
    (∀t≤calendar bs.length 4,¬pulse.fires (run x t)) ∧
    (∀t,pulse.fires (run x t) ↔ date bs.length 1≤t ∧
      (t-date bs.length 1)%17=0 ∧ Halts CTS.next CTS.halted (Shuttle.source bs)) ∧
    (Halts CTS.next CTS.halted (Shuttle.source bs) ↔ pulse.eventually x) :=
  ⟨shown (Nat.le_refl _) bs,silent (Nat.le_refl _) bs,train bs 1,(detects bs 1).symm⟩

end Rule30.LampStop.Sail
