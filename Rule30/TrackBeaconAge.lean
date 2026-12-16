import Rule30.TrackBeaconCalibrate
import Rule30.TrackBeaconParse

/-! Location, complete decoding, and the travel time for a genuine
live launch. Computing travel time requires the head bit, current length
and output appendant. It does not require reading the surviving tape. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
variable (q : Clock)

def reads (q : Clock) (x : Row) (k : Nat) (P w : Word) :=
  q.matchesAt x (q.row (age q k P w)) (3*k+width P w)

theorem digit (k : Nat) (P w : Word) :
    age q k P w % 2^(3*k+1)=2^(3*k) := by
  rw [age,Nat.pow_succ,Nat.mul_mod_mul_left]
  have e : bias q k%2=1 := basis.odd q k 6
  have f : code P w%2=0 := by cases w <;> rw [code] <;> omega
  rw [show (bias q k+code P w)%2=1 by omega,Nat.mul_one]

theorem locate {j k : Nat} {P Q u v : Word}
    (h : age q j P u%2^(3*k+width Q v)=age q k Q v%2^(3*k+width Q v)) : j=k := by
  rcases Nat.lt_trichotomy j k with e|e|e
  · have g := cut (j:=3*j+1) h (by omega)
    have d : 2^(3*j+1)∣age q k Q v :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 3*j+1≤3*k)) _
    rw [digit,Nat.mod_eq_zero_of_dvd d] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) g)
  · exact e
  have g := cut (j:=3*k+1) h (by unfold width;omega)
  have d : 2^(3*k+1)∣age q j P u :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 3*k+1≤3*j)) _
  rw [digit,Nat.mod_eq_zero_of_dvd d] at g
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) g.symm)

theorem decoded (j k : Nat) (P Q u v : Word) :
    reads q (q.row (age q j P u)) k Q v=true ↔ k=j ∧ Q=P ∧ v=u := by
  rw [reads,q.residue]
  constructor
  · intro h
    have e := locate q h
    subst j
    rw [age,age,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
    obtain ⟨x,y⟩ := split (cancel (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h))
    exact ⟨rfl,x.symm,y.symm⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

def extra (P v : Word) := code P v-code P []

theorem deposit (P u v : Word) : code P (u++v)=code P u+8^u.length*extra P v := by
  induction u with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.pow_zero,Nat.one_mul,extra]
    exact (Nat.add_sub_of_le (extend P [] v)).symm
  | cons b u ih =>
    rw [List.cons_append,code,code,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (8^u.length) 8,Nat.mul_assoc]
    omega

def fee (q : Clock) (k : Nat) (b : Bool) := 8*bias q (k+1)-(bias q k+2+16384*b.toNat)

def delay (q : Clock) (k : Nat) (P : Word) (n : Nat) (b : Bool) (v : Word) :=
  2^(3*k)*(fee q k b+8^n*extra P v)

theorem fee.strong (k : Nat) (b : Bool) :
    72563≤fee q k b ∧ bias q k+2+16384*b.toNat+fee q k b=8*bias q (k+1) := by
  have u := limits q k
  have v := limits q (k+1)
  unfold fee
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem positive (k : Nat) (P : Word) (n : Nat) (b : Bool) (v : Word) :
    0<delay q k P n b v := by
  have := fee.strong q k b
  exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)

theorem travel (k : Nat) (P : Word) (b : Bool) (u v : Word) :
    age q k P (b::u)+delay q k P (b::u).length b v=age q (k+1) P (u++v) := by
  rw [age,age,delay,code,deposit,List.length_cons,Nat.pow_succ,
    Nat.mul_comm (8^u.length) 8,Nat.mul_assoc,←Nat.mul_add,
    show 3*(k+1)=3*k+3 by omega,Nat.pow_add,show (2:Nat)^3=8 by decide,Nat.mul_assoc]
  congr 1
  have := fee.strong q k b
  omega

end Rule30.TrackBeacon
