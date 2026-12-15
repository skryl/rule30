import Rule30.CompassQueueFastRaw

/-! A one-bit-per-symbol Queue. Append uses bijective base two,
with digits one and two. The offset five makes all launches odd
after the command counter is removed, and gives positive pop costs
for both symbols. A length bound from the initial age and program
will disambiguate the end of the tape on a finite moving band. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary
open Pulse (Word)
open CTS (Program)
open Fast (Clock raw)

def body : Word → Nat
  | [] => 0
  | b::w => 1+b.toNat+2*body w

def age (k : Nat) (w : Word) := 2^k*(2*body w+5)
def pop (k : Nat) (b : Bool) := 2^k*(if b then 1 else 3)
def emit (p : Program) (k : Nat) (b : Bool) := production p (3*k) b
def cost (p : Program) (k : Nat) (b : Bool) (w : Word) :=
  pop k b+2^(k+1+w.length)*2*body (emit p k b)

theorem appended (u v : Word) : body (u++v)=body u+2^u.length*body v := by
  induction u with
  | nil => simp [body]
  | cons b u ih =>
    rw [List.cons_append,body,body,ih,List.length_cons,Nat.pow_succ',
        Nat.mul_assoc 2,Nat.mul_add 2]
    omega

theorem crossed (p : Program) (k : Nat) (b : Bool) (w : Word) :
    0<cost p k b w ∧ age k (b::w)+cost p k b w=age (k+1) (w++emit p k b) := by
  have h := Nat.two_pow_pos k
  constructor
  · unfold cost pop
    split <;> omega
  have a : age k (b::w)+pop k b=age (k+1) w := by
    rw [age,body,pop,age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
    congr 1
    cases b <;> simp [Bool.toNat] <;> omega
  rw [cost,←Nat.add_assoc,a,age,age,appended,Nat.mul_add 2,Nat.add_right_comm (2*body w),
    Nat.mul_add (2^(k+1)) (2*body w+5),Nat.pow_add 2 (k+1),
    Nat.mul_assoc (2^(k+1)),Nat.mul_assoc (2^(k+1)),
    Nat.mul_assoc (2^w.length),Nat.mul_left_comm (2^w.length)]

theorem bounds (w : Word) : 2^w.length≤body w+1 ∧ body w+2≤2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [body,List.length_cons,Nat.pow_succ 2 (w.length+1),Nat.pow_succ 2 w.length]
    rw [Nat.pow_succ] at ih
    cases b <;> simp [Bool.toNat] <;> omega

theorem injective (u v : Word) (h : body u=body v) : u=v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons a u => rw [body,body] at h;omega
  | cons b v ih =>
    cases u with
    | nil => rw [body,body] at h;omega
    | cons a u =>
      rw [body,body] at h
      have g : a=b := by cases a <;> cases b <;> simp [Bool.toNat] at h ⊢ <;> omega
      rw [g] at h ⊢
      rw [ih u (by omega)]

def capacity (c : Clock) (m k : Nat) := c.E.log2+k*(m-1)
def bits (c : Clock) (m k : Nat) (v : Word) :=
  k+(max (capacity c m k) v.length+3)

theorem room {c : Clock} {w : Word} (h : c.E=age 0 w) (m : Nat) :
    w.length≤capacity c m 0 := by
  have v := (bounds w).1
  rw [capacity,Nat.zero_mul,Nat.add_zero,h,age,Nat.pow_zero,Nat.one_mul,Nat.le_log2 (by omega)]
  omega

private theorem size (u : Word) {n : Nat} (h : u.length≤n) :
    2*body u+5<2^(n+3) := by
  have v := Nat.le_trans (bounds u).2 (Nat.pow_le_pow_right (by decide : 0<2)
    (show u.length+1≤n+1 by omega))
  rw [show n+3=n+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
  omega

private theorem member {a : Word} {s : List Word} (h : a∈s) :
    a.length≤s.flatten.length := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp h with e|e
    · rw [e];omega
    have g := ih e
    omega

theorem step {c : Clock} (p : Program) (k : Nat) (b : Bool) (w : Word)
    (h : (b::w).length≤capacity c (raw p).length k) :
    (w++emit p k b).length≤capacity c (raw p).length (k+1) := by
  have v : (emit p k b).length≤(raw p).length := by
    cases b
    · exact Nat.zero_le _
    apply member
    exact List.mem_ofFn.mpr ⟨phase p (3*k),rfl⟩
  rw [capacity,List.length_cons] at h
  rw [capacity,List.length_append,Nat.succ_mul]
  omega

theorem digit (k : Nat) (w : Word) :
    age k w%2^(k+1)=2^k := by
  rw [age,Nat.pow_succ,Nat.mul_mod_mul_left,show (2*body w+5)%2=1 by omega,Nat.mul_one]

theorem aligned (k : Nat) (w : Word) : 2^k∣age k w := Nat.dvd_mul_right ..

theorem position {c : Clock} {m j k : Nat} {u v : Word}
    (h : age j u%2^bits c m k v=age k v%2^bits c m k v) : j=k := by
  have s (r : Nat) (a : r≤k) : age j u%2^(r+1)=age k v%2^(r+1) := by
    have z : 2^(r+1)∣2^bits c m k v := Nat.pow_dvd_pow 2 (by unfold bits;omega)
    rw [←Nat.mod_mod_of_dvd (age j u) z,h,Nat.mod_mod_of_dvd _ z]
  rcases Nat.lt_trichotomy j k with b|b|b
  · have g := s j (by omega)
    have d : 2^(j+1) ∣ age k v := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) (aligned ..)
    rw [digit,Nat.mod_eq_zero_of_dvd d] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos j) g)
  · exact b
  have g := s k (by omega)
  have d : 2^(k+1) ∣ age j u := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) (aligned ..)
  rw [digit,Nat.mod_eq_zero_of_dvd d] at g
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) g.symm)

theorem compare {c : Clock} {m j k : Nat} {u v : Word}
    (l : u.length≤capacity c m j) :
    age j u%2^bits c m k v=age k v%2^bits c m k v ↔ j=k ∧ v=u := by
  constructor
  · intro h
    obtain rfl := position h
    rw [age,age,bits,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (size u (Nat.le_trans l (Nat.le_max_left _ _))),
      Nat.mod_eq_of_lt (size v (Nat.le_max_right _ _))] at h
    have s := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) h
    exact ⟨rfl,injective v u (by omega)⟩
  rintro ⟨rfl,rfl⟩
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary
