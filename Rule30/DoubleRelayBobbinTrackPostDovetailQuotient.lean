import Rule30.DoubleRelayBobbinTrackPostDovetailEcho

/-! Invert an arrival over every moving scale whose odd part is free of the full odd courier divisor. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Collision

/-- The scale can include arbitrary powers of five.
Only a simultaneous factor of 5 and 1609 is excluded. -/
theorem clean {P : Nat} (h : P%8045≠0) (n : Nat) : (P*2^n)%8045≠0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

def coarse (S R : Nat) := (R+64360*126)/(64361*S)

def offset (S d : Nat) :=
  if d=0 then 0 else if d=S%8045 then 1 else if d=(2*S)%8045 then 2 else 3

def turns (S R : Nat) :=
  let b := coarse S R
  b + offset S ((R-S*b)%8045)

def date (S R : Nat) := S*turns S R
def hops (S R : Nat) := (R-date S R)/64360

variable {S R q k g : Nat}

private theorem distinct {j k : Nat} (z : S%8045≠0) (a : j≤3) (b : k<j) :
    S*j%8045 ≠ S*k%8045 := by
  intro e
  have d : 8045∣S*(j-k) := by
    rw [Nat.mul_sub]
    have f := Nat.mod_add_div (S*j) 8045
    have g := Nat.mod_add_div (S*k) 8045
    rw [e] at f
    refine ⟨S*j/8045-S*k/8045,?_⟩
    rw [Nat.mul_sub]
    omega
  have h := Nat.dvd_gcd (Nat.dvd_mul_left 8045 S) d
  rw [Nat.gcd_mul_left, show Nat.gcd 8045 (j-k)=1 by
    rcases (show j-k=1 ∨ j-k=2 ∨ j-k=3 by omega) with l|l|l <;> rw [l] <;> decide,
    Nat.mul_one] at h
  exact z (Nat.mod_eq_zero_of_dvd h)

theorem resolve {j : Nat} (z : S%8045≠0) (a : j≤3) :
    offset S ((S*j)%8045)=j := by
  have p := fun k (l:k<j) => distinct z a l
  unfold offset
  rw [Nat.mul_comm 2 S]
  rcases (show j=0∨j=1∨j=2∨j=3 by omega) with rfl|rfl|rfl|rfl
  · simp
  · simp [z]
  · simpa [p 0 (by decide),p 1 (by decide)] using
      show (if S*2%8045=S*0%8045 then 0 else if S*2%8045=S*1%8045 then 1 else 2)=2 by
        rw [if_neg (p 0 (by decide)),if_neg (p 1 (by decide))]
  simpa using
    show (if S*3%8045=S*0%8045 then 0 else if S*3%8045=S*1%8045 then 1 else
      if S*3%8045=S*2%8045 then 2 else 3)=3 by
      rw [if_neg (p 0 (by decide)),if_neg (p 1 (by decide)),if_neg (p 2 (by decide))]

theorem bracket (p : 0<S) (l : g≤3*S)
    (b : R+64360*126+64360*g=64361*S*q) :
    coarse S R≤q ∧ q≤coarse S R+3 := by
  have z : 0<64361*S := by omega
  have e := Nat.mod_add_div (R+64360*126) (64361*S)
  have u := Nat.mod_lt (R+64360*126) z
  unfold coarse
  constructor
  · apply Nat.le_of_mul_le_mul_left _ z
    omega
  apply Nat.le_of_not_lt
  intro d
  have h := Nat.mul_le_mul_left (64361*S) (show (R+64360*126)/(64361*S)+4≤q by omega)
  rw [Nat.mul_add] at h
  omega

/-- The high quotient is off by at most three. Four small
residues modulo 8045 distinguish all four corrections. -/
theorem recover (z : S%8045≠0) (l : g≤3*S) (t : g+126+k=S*q)
    (e : R=S*q+64360*k) :
    turns S R=q ∧ date S R=S*q ∧ hops S R=k := by
  have a := bracket (by omega : 0<S) l (R:=R) (q:=q) (by rw [Nat.mul_assoc];omega)
  let b := coarse S R
  have u : S*(q-b)=S*q-S*b := Nat.mul_sub _ _ _
  have h : S*b≤S*q := Nat.mul_le_mul_left _ a.1
  have v : (R-S*b)%8045=(S*(q-b))%8045 := by rw [u];omega
  have c : turns S R=q := by
    change b+offset S ((R-S*b)%8045)=q
    rw [v,resolve z (by unfold b;omega)]
    unfold b;omega
  refine ⟨c,by rw [date,c],?_⟩
  rw [hops,date,c,e,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

end Collision

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
