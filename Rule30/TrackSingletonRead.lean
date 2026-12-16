import Rule30.TrackSingletonWait

/-! Each complete address and word can be verified by a finite
band on the moving clock. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open TrackBeacon (Word tip)
set_option Elab.async false

variable (q : Clock)
def width (k : Nat) (v : Word) := 3*k+(96+(3*v.length+3))

theorem digit (k : Nat) (u : Word) :
    age q k u%2^(3*k+1)=2^(3*k) := by
  have h := odd q k u.length (tip u)
  rw [age,Nat.pow_succ,Nat.mul_mod_mul_left,scale,
    show (low q k u.length (tip u)+2^96*Queue.body u)%2=1 by omega,Nat.mul_one]

theorem index {j k : Nat} {u v : Word}
    (h : age q j u%2^(width k v)=age q k v%2^(width k v)) : j=k := by
  have f (r : Nat) (l : r≤k) :
      age q j u%2^(3*r+1)=age q k v%2^(3*r+1) := by
    have b : 2^(3*r+1)∣2^(width k v) := Nat.pow_dvd_pow 2 (by unfold width;omega)
    rw [←Nat.mod_mod_of_dvd (age q j u) b,h,Nat.mod_mod_of_dvd _ b]
  rcases Nat.lt_trichotomy j k with a|a|a
  · have z := f j (by omega)
    have d : 2^(3*j+1) ∣ age q k v :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show 3*j+1≤3*k by omega)) _
    rw [digit,Nat.mod_eq_zero_of_dvd d] at z
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) z)
  · exact a
  have z := f k (by omega)
  have d : 2^(3*k+1) ∣ age q j u :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show 3*k+1≤3*j by omega)) _
  rw [digit,Nat.mod_eq_zero_of_dvd d] at z
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) z.symm)

theorem higher (k : Nat) (u : Word) :
    (low q k u.length (tip u)+scale*Queue.body u)/scale=4+Queue.body u := by
  have h := limits q k u.length (tip u)
  unfold scale at *
  omega

theorem identify {k : Nat} {u v : Word}
    (h : age q k u%2^(width k v)=age q k v%2^(width k v)) : u=v := by
  rw [age,age,width,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
  have g := congrArg (fun z : Nat => z/scale) (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h)
  dsimp only at g
  rw [Nat.pow_add,show 2^96=scale by rfl,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    higher,higher] at g
  have b : 4+Queue.body v<2^(3*v.length+3) := by
    rw [Nat.pow_add]
    have s := Queue.bounded v
    omega
  rw [Nat.mod_eq_of_lt b] at g
  have a := Nat.mod_add_div (4+Queue.body u) (2^(3*v.length+3))
  rw [g] at a
  apply Queue.Fast.tape
  rw [show Queue.body u=Queue.body v+2^(3*v.length+3)*((4+Queue.body u)/2^(3*v.length+3))
    by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

def reads (x : Row) (k : Nat) (v : Word) :=
  q.matchesAt x (q.row (age q k v)) (width k v)

theorem parsed (j k : Nat) (u v : Word) :
    reads q (q.row (age q j u)) k v=true ↔ k=j ∧ v=u := by
  rw [reads,q.residue]
  constructor
  · intro h
    have e := index q h
    subst j
    exact ⟨rfl,(identify q h).symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

end Rule30.TrackSingleton
