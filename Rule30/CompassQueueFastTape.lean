import Rule30.CompassQueueFastBand

/-! One finite moving band distinguishes a proposed complete tape.
The three extra digits include the first empty record. Testing larger
tapes may require arbitrarily wide bands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast
open Pulse (Word)

def precision (j : Nat) (w : Word) := j+(3*w.length+3)

theorem digit (j : Nat) (w : Word) :
    launch j w%2^(j+1)=2^j := by
  rw [formula,Nat.pow_succ,Nat.mul_mod_mul_left]
  have h := twice w
  rw [show (body w+1)%2=1 by omega,Nat.mul_one]

theorem position {j k : Nat} {u v : Word}
    (h : launch j u%2^(precision k v)=launch k v%2^(precision k v)) : j=k := by
  have s (r : Nat) (a : r≤k) : launch j u%2^(r+1)=launch k v%2^(r+1) := by
    have z : 2^(r+1)∣2^(precision k v) := Nat.pow_dvd_pow 2 (by unfold precision;omega)
    rw [←Nat.mod_mod_of_dvd (launch j u) z,h,Nat.mod_mod_of_dvd _ z]
  rcases Nat.lt_trichotomy j k with b|b|b
  · have g := s j (by omega)
    have d : 2^(j+1) ∣ launch k v := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) (aligned ..)
    rw [digit,Nat.mod_eq_zero_of_dvd d] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos j) g)
  · exact b
  have g := s k (by omega)
  have d : 2^(k+1) ∣ launch j u := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) (aligned ..)
  rw [digit,Nat.mod_eq_zero_of_dvd d] at g
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) g.symm)

theorem tape (u v : Word) (h : body u%2^(3*v.length+3)=body v) : u=v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons b w =>
      change body (b::w)%8=0 at h
      rw [body] at h
      cases b <;> simp [Bool.toNat] at h <;> omega
  | cons b v ih =>
    rw [List.length_cons,show 3*(v.length+1)+3=3+(3*v.length+3) by omega,
      Nat.pow_add,show 2^3=8 by decide] at h
    cases u with
    | nil =>
      rw [body,Nat.zero_mod,body] at h
      omega
    | cons a u =>
      have e := congrArg (fun t : Nat => t%8) h
      have q := congrArg (fun t : Nat => t/8) h
      dsimp only at e q
      rw [Nat.mod_mul_right_mod,body,body] at e
      rw [Nat.mod_mul_right_div_self,body,body,
        show (4+2*a.toNat+8*body u)/8=body u by cases a <;> simp [Bool.toNat] <;> omega,
        show (4+2*b.toNat+8*body v)/8=body v by cases b <;> simp [Bool.toNat] <;> omega] at q
      have f : a=b := by cases a <;> cases b <;> simp [Bool.toNat] at * <;> omega
      rw [f,ih u q]

theorem comparison (j : Nat) (u v : Word) :
    launch j u%2^(precision j v)=launch j v%2^(precision j v) ↔ u=v := by
  refine ⟨?_,fun e => by rw [e]⟩
  intro e
  rw [formula,formula,precision,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at e
  have s := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) e
  have b : body v+1<2^(3*v.length+3) := by
    rw [Nat.pow_add]
    have h := bounded v
    omega
  rw [Nat.mod_eq_of_lt b] at s
  have a := Nat.mod_add_div (body u+1) (2^(3*v.length+3))
  rw [s] at a
  apply tape
  rw [show body u=body v+2^(3*v.length+3)*((body u+1)/2^(3*v.length+3)) by omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

namespace Clock
variable (c : Clock)

def parse (y : Row) (j : Nat) (v : Word) :=
  c.check y (launch j v) (precision j v)

theorem parsed {n j : Nat} {u : Word} (a : c.E+n=launch j u) (k : Nat) (v : Word) :
    c.parse (c.row n) k v=true ↔ k=j ∧ v=u := by
  rw [parse,c.test,a]
  constructor
  · intro h
    have b := position h
    subst k
    exact ⟨rfl,((comparison ..).mp h).symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

/-- The next tap is the highest cell where a one differs from a
zero with identical surviving tape. Both ages are measured from
the same installed row. -/
theorem contrast {n m j : Nat} {w : Word}
    (h : c.E+n=launch j (true::w)) (g : c.E+m=launch j (false::w)) :
    Rightmost (c.row n) (c.row m) (c.tap (j+1)) := by
  rw [formula,body,Nat.mul_add,Nat.mul_add] at h g
  simp [Bool.toNat] at h g
  rw [show n=m+2^(j+1) by rw [Nat.pow_succ];omega]
  exact c.front m _

end Clock
end Rule30.Rotor.Front.Pair.Compass.Queue.Fast
