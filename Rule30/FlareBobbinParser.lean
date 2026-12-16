import Rule30.FlareBobbin

/-! A finite moving band identifies an exact position FIFO and a unique positive-duration step whenever it has another one to remove. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {c : Clock} {s y : Memory} {k i j t n : Nat}

def capacity (c : Clock) (k : Nat) := c.E.log2+k
def bits (c : Clock) (k : Nat) (s : Memory) :=
  3*k+(3*max (capacity c k) s.ones.length+6)

def parse (c : Clock) (x : Row) (k : Nat) (s : Memory) :=
  c.check x (age k s) (bits c k s)

theorem aligned (k : Nat) (s : Memory) : 2^(3*k)∣age k s := Nat.dvd_mul_right ..

theorem low (k : Nat) (s : Memory) : age k s%2^(3*k+1)=2^(3*k) := by
  rw [age,Nat.pow_succ,Nat.mul_mod_mul_left,show size s%2=1 by unfold size;omega,
    Nat.mul_one]

theorem position (h : age i s%2^(bits c j y)=age j y%2^(bits c j y)) : i=j := by
  have f (r : Nat) (u : r≤j) : age i s%2^(3*r+1)=age j y%2^(3*r+1) := by
    have v : 2^(3*r+1)∣2^(bits c j y) := Nat.pow_dvd_pow 2 (by unfold bits;omega)
    rw [←Nat.mod_mod_of_dvd (age i s) v,h,Nat.mod_mod_of_dvd _ v]
  rcases Nat.lt_trichotomy i j with q|q|q
  · have g := f i (by omega)
    have d : 2^(3*i+1)∣age j y := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (aligned ..)
    rw [low,Nat.mod_eq_zero_of_dvd d] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) g)
  · exact q
  have g := f j (by omega)
  have d : 2^(3*j+1)∣age i s := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (aligned ..)
  rw [low,Nat.mod_eq_zero_of_dvd d] at g
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) g.symm)

theorem parsed (e : c.E+t=age i s) (l : s.ones.length≤capacity c i)
    (j : Nat) (y : Memory) : parse c (c.row t) j y=true ↔ i=j ∧ y=s := by
  rw [parse,c.test,e]
  constructor
  · intro h
    obtain rfl := position h
    rw [age,age,bits,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (width s (Nat.le_trans l (Nat.le_max_left _ _))),
      Nat.mod_eq_of_lt (width y (Nat.le_max_right _ _))] at h
    exact ⟨rfl,unique (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h.symm)⟩
  rintro ⟨rfl,rfl⟩
  rfl

def Move (c : Clock) (x : Row) (d : Nat) :=
  ∃ k s,parse c x k s=true ∧ s.ones≠[] ∧ d=age (k+1) (removeOne s)-age k s

def Ready (c : Clock) (k t : Nat) (s : Memory) :=
  c.E+t=age k s ∧ s.ones.length≤capacity c k

theorem start (e : c.E=age 0 s) : Ready c 0 0 s := ⟨e,room e⟩

theorem transition (h : Ready c k t s) :
    ((∃ d,Move c (c.row t) d) ↔ s.ones≠[]) ∧
    (∀ d, Move c (c.row t) d →
      0<d ∧ Ready c (k+1) (t+d) (removeOne s)) ∧
    ∀ a b,Move c (c.row t) a → Move c (c.row t) b → a=b := by
  have v (d : Nat) : Move c (c.row t) d ↔
      s.ones≠[] ∧ d=age (k+1) (removeOne s)-age k s := by
    constructor
    · rintro ⟨i,y,u,b,w⟩
      obtain ⟨rfl,rfl⟩ := (parsed h.1 h.2 i y).mp u
      exact ⟨b,w⟩
    rintro ⟨b,rfl⟩
    exact ⟨k,s,(parsed h.1 h.2 ..).mpr ⟨rfl,rfl⟩,b,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨d,u⟩
    exact ((v d).mp u).1
  · exact fun b => ⟨_,(v _).mpr ⟨b,rfl⟩⟩
  · intro d m
    have l := increasing k s
    have q := ((v d).mp m).2
    obtain ⟨e,y⟩ := h
    have g := grows s
    unfold capacity at y
    refine ⟨by omega,by omega,?_⟩
    unfold capacity
    omega
  exact fun a b f g => ((v a).mp f).2.trans ((v b).mp g).2.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin
