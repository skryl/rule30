import Rule30.TrackSingletonTriple

/-! Calibrated probes on an arbitrary installation with age E.
The base clock q determines the code, while c supplies all raw tap
values. A station changes western taps and can change their polarity.
This comparison still works for every rank. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false


variable (q c : Clock) (k : Nat)

def sample (c : Clock) (x : Row) (i a : Nat) :=
  x (c.tap i) ^^ c.row (c.offset a (i+1)) (c.tap i)

theorem matched (s i a n : Nat) (e : c.E+s=a+2^i*n) :
    sample c (c.row s) i a=decide (n%2=1) := by
  have f := c.offset_age a (i+1)
  have h : s+2^(i+1)*(c.E+1)=c.offset a (i+1)+2^i*n := by omega
  have r := c.periodic s (i+1) (c.E+1) _ (c.decrease i)
  rw [h,c.stride] at r
  rw [sample,←r]
  generalize c.row _ _ = z
  cases z <;> cases decide (n%2=1) <;> decide

def data (n : Nat) (x : Row) :=
  sample c x (3*k+place k) (2^(3*k)*low q k n false)

def look (n : Nat) (b : Bool) (x : Row) :=
  sample c x (3*k+100) (2^(3*k)*(low q k n b+scale*(4+2*b.toNat)))

theorem dataAge (s : Nat) (u : Word) (t : c.E+s=age q k u) :
    data q c k u.length (c.row s)=tip u := by
  have h : low q k u.length (tip u)=low q k u.length false + unit k*(tip u).toNat := by
    simp only [low,Nat.mul_add,Bool.toNat_false,Nat.mul_zero]
    omega
  let e := (tip u).toNat + 2^(96-place k)*Queue.body u
  have m : scale=unit k*2^(96-place k) := by
    rw [unit,←Nat.pow_add,Nat.add_sub_of_le (Nat.le_trans (layout k).2.1 (by decide))]
    rfl
  have v : c.E+s=2^(3*k)*low q k u.length false+2^(3*k+place k)*e := by
    rw [t,age,h,m,Nat.pow_add,Nat.mul_assoc (2^(3*k)),←Nat.mul_add]
    unfold e unit
    rw [Nat.mul_add (2^place k),←Nat.mul_assoc _ (2^(96-place k)),Nat.add_assoc]
  rw [data,matched c _ _ _ _ v]
  have b : 2∣2^(96-place k)*Queue.body u := Nat.dvd_mul_right_of_dvd
    (Nat.dvd_trans (by decide : 2∣2^1) (Nat.pow_dvd_pow 2 (by have := layout k;omega))) _
  unfold e
  cases tip u
  · rw [Bool.toNat_false,decide_eq_false (by omega)]
  rw [Bool.toNat_true,decide_eq_true (by omega)]

theorem lookAge (s : Nat) (b : Bool) (u : Word) (t : c.E+s=age q k (b::u)) :
    look q c k (b::u).length b (c.row s)=tip u := by
  have g : c.E+s=
      2^(3*k)*(low q k (b::u).length b+scale*(4+2*b.toNat))+
      2^(3*k+100)*(Queue.body u/2) := by
    rw [t,age,show tip (b::u)=b by rfl,Queue.body,Nat.mul_add scale,←Nat.add_assoc,
      Nat.mul_add (2^(3*k)),Nat.pow_add,Nat.mul_assoc]
    congr 2
    have h := Queue.twice u
    unfold scale
    omega
  rw [look,matched c _ _ _ _ g]
  cases u with
  | nil => decide
  | cons e v =>
    rw [Queue.body,show tip (e::v)=e by rfl]
    cases e
    · rw [decide_eq_false (by simp;omega)]
    rw [decide_eq_true (by simp;omega)]

end Rule30.TrackSingleton
