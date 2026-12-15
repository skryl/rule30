import Rule30.WatchHeadCanalBarsGeneration

/-! A short correction of the raw age before installation permits
one physical contact site across all flag words. The correction
is reversed by whole oscillator cycles before tick zero. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable.Duplex (T ray)
set_option maxRecDepth 4500

def adjust (n : Nat) (xs : Bits) := 11*(600*epoch n xs%943)
def shift (n : Nat) (xs : Bits) := (seed program).P*adjust n xs
def prepared (n : Nat) (xs : Bits) := contact n xs+shift n xs
def starting (n : Nat) (xs w : Bits) := launch 0 (input xs w)-adjust n xs
def budget (n b : Nat) := Duel.budget (extent n b)+2^28*10373+n+2
def K (n : Nat) (xs : Bits) := 2*budget n xs.length-prepared n xs/943
def count (n : Nat) (xs : Bits) := K n xs-prepared n xs
def point (n b : Nat) : Int := 264+943*↑(2*budget n b)
def tempo (n : Nat) (xs : Bits) := T (K n xs)
def release (n : Nat) (xs : Bits) := tempo n xs-shift n xs
def stamp (n : Nat) (xs : Bits) := Cable.Oscillator.delay (tempo n xs)-shift n xs

private theorem large (w : Bits) (h : 5≤w.length) : 10373≤launch 0 w := by
  rw [formula,Nat.pow_zero,Nat.one_mul]
  cases w with
  | nil => simp at h
  | cons a w =>
    cases w with
    | nil => simp at h
    | cons b w =>
      cases w with
      | nil => simp at h
      | cons c w =>
        cases w with
        | nil => simp at h
        | cons d w =>
          cases w with
          | nil => simp at h
          | cons e w => rw [digit,digit,digit,digit,digit];omega

variable (n : Nat) (xs : Bits)

theorem smallAdjust : adjust n xs<10373 := by unfold adjust;omega

theorem offset (w : Bits) (p : Pivot.domain n w) :
    starting n xs w+adjust n xs=launch 0 (input xs w) := by
  apply Nat.sub_add_cancel
  apply Nat.le_trans (Nat.le_of_lt (smallAdjust n xs))
  apply large
  rw [sizeInput n xs w p];unfold extent size;omega

theorem strobe : prepared n xs=(seed program).P*(adjust n xs+epoch n xs) := by
  rw [prepared,contact,shift,Nat.mul_add,Nat.add_comm]

theorem phase : 11∣shift n xs := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _

theorem corrected : 943∣prepared n xs := by
  rw [strobe]
  apply Nat.dvd_mul_left_of_dvd
  rw [adjust,Nat.dvd_iff_mod_eq_zero];omega

theorem room : prepared n xs+n+2≤budget n xs.length := by
  have := bound n xs
  have := smallAdjust n xs
  rw [prepared,shift,Tide.period,budget];omega

theorem range :
    budget n xs.length≤K n xs ∧ K n xs≤2*budget n xs.length := by
  have := room n xs
  unfold K;omega

theorem installedAt : Cable.Duplex.point (K n xs) (prepared n xs)=point n xs.length := by
  have u := corrected n xs
  have r := room n xs
  rw [Cable.Duplex.point,ray,Cable.Oscillator.coordinate,T,point,K]
  omega

theorem fits : prepared n xs+count n xs=K n xs :=
  Nat.add_sub_of_le (by have := room n xs;have := (range n xs).1;omega)

theorem enough : n+2≤count n xs := by
  have := room n xs;have := (range n xs).1;rw [count];omega

theorem duration : shift n xs+release n xs=tempo n xs := by
  apply Nat.add_sub_of_le
  have h := fits n xs
  unfold prepared at h
  unfold tempo T;omega

theorem lossTime : shift n xs+stamp n xs=Cable.Oscillator.delay (tempo n xs) := by
  apply Nat.add_sub_of_le
  have := duration n xs
  unfold Cable.Oscillator.delay;omega

theorem absolute : ray (K n xs)+↑(shift n xs)+↑(contact n xs)=point n xs.length := by
  rw [←installedAt,Cable.Duplex.point,prepared,Nat.add_comm,Int.add_assoc,Int.natCast_add]

theorem quiet : Duel.budget (extent n xs.length)<release n xs := by
  have r := room n xs
  have u := (range n xs).1
  have v := duration n xs
  unfold budget prepared at r
  unfold budget at u
  unfold tempo T at v;omega

end Rule30.SparseTag.Square.Bars
