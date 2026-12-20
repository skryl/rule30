import Rule30.TrackSpoolQuotientDelayTrailPanel

/-!
The control operation can take any prescribed finite number of ticks
and use any prescribed finite header. The following spacings give a
constructive upper bound, deliberately sacrificing efficiency.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

structure Format where
  panel : Panel
  limit : Nat
  hold : Nat

namespace Format
variable (f : Format)

def base := 2*f.panel.width+136*f.limit+2*f.hold+300
def level : Nat → Nat
  | 0 => f.base
  | i+1 => f.base+272*2^(level i)
def weight (i : Nat) := 2^(f.level i)
def cap : Nat → Nat
  | 0 => f.limit+1
  | i+1 => 2^(f.level i+1)
def tap (i : Nat) := f.panel.dial.tap (f.level i)
def ray (i : Nat) := (0:Int)-1-↑(f.tap i)
def charge (i : Nat) (b : Bool) := if b then f.weight i else 0
def pack (i : Nat) : Word → Nat
  | [] => 0
  | b::v => f.charge i b + pack (i+1) v

theorem rises (i : Nat) : f.level i<f.level (i+1) := by
  have a : f.level i<2^(f.level i) := Nat.lt_two_pow_self
  rw [level]
  omega

theorem ordered {i j : Nat} (h : i<j) : f.level i<f.level j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases k : i=j
    · exact k ▸ f.rises i
    exact Nat.lt_trans (ih (by omega)) (f.rises j)

theorem fits (i : Nat) : f.cap i≤f.weight i := by
  cases i with
  | zero =>
    have a : f.base<2^f.base := Nat.lt_two_pow_self
    rw [cap,weight,level]
    unfold base at *
    omega
  | succ i => exact Nat.pow_le_pow_right (by decide) (f.rises i)

theorem shift (i m : Nat) (h : m<f.cap i) (b : Bool) :
    m+f.charge i b<f.cap (i+1) := by
  have a := f.fits i
  rw [cap,Nat.pow_succ,charge]
  unfold weight at *
  split <;> omega

theorem multiple (i : Nat) (w : Word) : f.weight i ∣ f.pack i w := by
  induction w generalizing i with
  | nil => rw [pack];exact Nat.dvd_zero _
  | cons b w ih =>
    rw [pack]
    apply Nat.dvd_add
    · rw [charge]
      split
      · exact Nat.dvd_refl _
      exact Nat.dvd_zero _
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt (f.rises i))) (ih _)

theorem clearance (i m : Nat) (h : m<f.cap i) :
    f.panel.edge m+2*f.hold+2<f.tap i ∧ f.panel.width+2*f.hold+2<f.tap i := by
  have a := (f.panel.bounds (f.level i)).1
  unfold tap Panel.edge
  generalize f.panel.dial.tap (f.level i)=t at a ⊢
  cases i with
  | zero => rw [level] at a; rw [cap] at h; unfold base at a;omega
  | succ i =>
    rw [level] at a
    rw [cap,Nat.pow_succ] at h
    unfold base at a
    omega

theorem distance (i : Nat) :
    f.tap i+136*f.weight i+2*f.hold+2<f.tap (i+1) := by
  have a := (f.panel.bounds (f.level i)).2
  have b := (f.panel.bounds (f.level (i+1))).1
  unfold tap weight
  generalize f.panel.dial.tap (f.level (i+1))=v at b ⊢
  rw [level] at b
  unfold base at b
  omega

theorem rank (i : Nat) : i+f.base≤f.level i := by
  induction i with
  | zero => simp [level]
  | succ i ih => have := f.rises i;omega

end Format
end Rule30.TrackSpool.Quotient.Delay.Trail
