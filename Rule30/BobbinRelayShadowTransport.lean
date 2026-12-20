import Rule30.BobbinRelayShadowInstall

/-!
A diagnostic at a late, generated scan output. One change is visible
on every third receiving ray at every later second-layer return inside
the tested interval. The next single tick is sensitive to its own
output contact. A separate cancellation proof describes what happens
if the first change alone is followed through both steps.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Port
open RingScan
set_option Elab.async false

variable {x : Tape} {p d e : Nat} {q : Bool}

def first (d : Nat) := date d 1
def second (d : Nat) := date d 2
def sendCopy (x : Tape) (d p : Nat) (v : Bool) := replace (atTime x (first d)) p v

theorem order (pd : p<d) (de : d<e) : first d<second e :=
  (wait dark d e 1 p (by omega) de pd).1

theorem next (he : 2≤e) : first e=second e+1 := by
  have : e<2^e := Nat.lt_two_pow_self
  unfold first second date
  omega

theorem present (h : Wire (scan x) p q) (pd : p<d) :
    atTime x (first d) p=q := by
  rw [first,observe _ _ _ _ (by omega) pd,passes,passes,h.level _ (by omega)]

theorem arrives (h : Wire (scan x) p q) (m : Nat) (pe : p+3*m<e) (he : 2≤e) :
    atTime x (second e) (p+3*m)=q := by
  rw [second,observe _ _ _ _ he pe,passes,passes,passes,(h.later m).open]

theorem switched (h : Wire (scan x) p q) (m : Nat) (v : Bool)
    (pd : p+3*m<d) (de : d<e) :
    atTime (sendCopy x d p v) (second e-first d) (p+3*m)=v := by
  have h' (i : Nat) (hi : i<d) :
      sendCopy x d p v i=replace (scan x) p v i := by
    rw [sendCopy,replace,replace,first,observe _ _ _ _ (by omega) hi]
    rfl
  exact (wait _ d e 1 _ (by omega) de pd).2.trans
    ((same_prefix h' _ pd).trans (h.overwrite v m))

theorem returned (y : Tape) (j : Nat) (hi : j<d) (de : d<e) :
    atTime y (first e-first d) j=y j := by
  have a : d < 2^d := Nat.lt_two_pow_self
  have b := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt de)
  rw [run_eq,← cyclic _ _ d _ hi,
    show first e-first d+2^d=0+2^e by unfold first date;omega,cyclic _ _ e _ (by omega)]
  rfl

theorem canceled (h : Wire (scan x) p q) (m : Nat) (v : Bool) (pos : 0<m)
    (pd : p+3*m<d) (de : d<e) :
    atTime (sendCopy x d p v) (first e-first d) (p+3*m)=q := by
  rw [returned _ _ pd de,sendCopy,replace,if_neg (by omega)]
  exact present (h.later m) pd

private theorem oneStep (y : Tape) (i : Nat) (v : Bool) (eq : atTime y 1 i=y i) :
    atTime (replace y i v) 1 i=v := by
  rw [run_eq,steps,steps] at eq ⊢
  match i with
  | 0 => simp [push,replace]
  | 1 =>
    rw [push] at eq
    simp [push,replace]
    cases h : y 0 <;> simp [h] at eq ⊢
  | i+2 =>
    rw [push] at eq
    have n : i+1≠i+2 := by omega
    have m : i≠i+2 := by omega
    simp only [push,replace,if_pos,if_neg n,if_neg m]
    cases h : y (i+1) || y i <;> simp [h] at eq ⊢

theorem reload (h : Wire (scan x) p q) (m : Nat) (v : Bool) (pe : p+3*m<e)
    (he : 2≤e) : atTime (replace (atTime x (second e)) (p+3*m) v) 1 (p+3*m)=v := by
  apply oneStep
  rw [following,← next he,arrives h m pe he,present (h.later m) pe]

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Port
