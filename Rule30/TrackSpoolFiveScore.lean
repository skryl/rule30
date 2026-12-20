import Rule30.TrackSpoolFiveFourth
import Rule30.TrackSpoolShift

/-! Closed arithmetic after the fourth X. On any word with
one to four cold sites, assign each live site an integer weight
from the final and incoming panels. The sum, shifted left by
2d-1 places, is the packed zero queue. Every further turn shifts
it right by one place. This is a source identity, not an assertion
that Rule 30 has computed the sum on a single panel. -/
namespace Rule30.TrackSpool.Five.Fourth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1200000

def units (p q : Bool) (u : Count) : Word → Nat
  | [] => 0
  | b::bs => (if b then weight 8 p q u else 0)+units p q (u.move b) bs
def score (bs : Word) :=
  let v := Count.zero.finish bs
  units v.p v.second .zero bs
def packed (d : Nat) (bs : Word) := 2^(2*d-1)*score bs

variable {n d : Nat} {bs : Word}

theorem multiply (n : Nat) (p q : Bool) (u : Count) :
    weight (n*8) p q u=n*weight 8 p q u := by
  cases u <;> cases p <;> cases q <;> simp [weight] <;> omega

theorem amount (n : Nat) (p q : Bool) (u : Count) (bs : Word) :
    emit (branch (n*8) p q false) u bs=Choice.zeros (n*units p q u bs) := by
  induction bs generalizing u with
  | nil => simp [units,emit,Choice.zeros]
  | cons b bs ih =>
    rw [emit,units,ih,Nat.mul_add,Choice.zeros,Choice.zeros,←Lanes.extend]
    cases b <;> simp [branch,multiply,Choice.zeros]

theorem scale (a : 0<d) : Depth.maximum d=2^(2*d-2)*8 := by
  rw [Depth.maximum,Depth.live,show d+(d+1)=2*d-2+3 by omega,Nat.pow_add]

theorem unroll (a : 0<d) (c : 0<bs.count false) :
    line (Depth.maximum d) bs=Choice.zeros (2^(2*d-2)*score bs) := by
  have e : (Count.zero.finish bs).clear=false := by
    rw [Count.total,Count.fresh,decide_eq_false (by omega)]
  unfold line score
  simp only [e,scale a,amount]

theorem start (a : 0<d) (c : 0<bs.count false) (h : bs.count false≤4) :
    Code.epoch (Depth.source d bs) (2*d+10)=Weave.start table (Shift.queue (packed d bs)) := by
  have e : (Count.zero.finish bs).clear=false := by
    rw [Count.total,Count.fresh,decide_eq_false (by omega)]
  rw [epoch a (by simpa [Count.fits,Count.val] using h),e,unroll a c,packed,
    show 2*d-1=2*d-2+1 by omega,Nat.pow_succ',Nat.mul_assoc,Shift.even]

theorem rounds (a : 0<d) (c : 0<bs.count false) (h : bs.count false≤4) (k : Nat) (y : Bool) :
    let j := packed d bs/2^k
    Code.epoch (Depth.source d bs) (2*d+10+2*k+y.toNat)=
      (⟨Weave.slot (Shift.phase j),
        Lanes.text (Shift.phase j) y (Choice.zeros (Shift.size j))⟩ : Window.Config) := by
  have w := Shift.epoch (start a c h) k
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,w];rfl
  rw [Bool.toNat_true,Code.epoch,w,Weave.first];rfl

theorem exhausted (a : 0<d) (c : 0<bs.count false) (h : bs.count false≤4) (k : Nat) :
    (Code.epoch (Depth.source d bs) (2*d+10+2*k)).tape=[] ↔ packed d bs<2^k := by
  rw [Shift.epoch (start a c h),Weave.start,Weave.empty,←Shift.turns,Shift.done]

end Rule30.TrackSpool.Five.Fourth
