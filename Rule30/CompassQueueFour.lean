import Rule30.CompassQueueFastRaw

/-! A more compact age for the same finite-band Queue reader.
Remove complete radix-four zeros to count completed commands.
The next digit is one at exhaustion, two on a zero and three on a one.
The remaining digits are ordinary tape bits plus one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Four
open Pulse (Word)
open CTS (Program)

def body : Word → Nat
  | [] => 0
  | b::w => 1+b.toNat+4*body w

def age (k : Nat) (w : Word) := 4^k*(body w+1)
def bits (k : Nat) (w : Word) := 2*(k+w.length+1)
def pop (k : Nat) (b : Bool) := 4^k*(if b then 1 else 2)
def emit (p : Program) (k : Nat) (b : Bool) := production p (3*k) b
def cost (p : Program) (k : Nat) (b : Bool) (w : Word) :=
  pop k b+4^(k+1+w.length)*body (emit p k b)

theorem appended (u v : Word) : body (u++v)=body u+4^u.length*body v := by
  induction u with
  | nil => simp [body]
  | cons b u ih =>
    rw [List.cons_append,body,body,ih,List.length_cons,Nat.pow_succ',
        Nat.mul_assoc 4,Nat.mul_add 4]
    omega

theorem crossed (p : Program) (k : Nat) (b : Bool) (w : Word) :
    0<cost p k b w ∧ age k (b::w)+cost p k b w=age (k+1) (w++emit p k b) := by
  have h := Nat.pow_pos (by decide : 0<4) (n:=k)
  constructor
  · unfold cost pop
    split <;> omega
  have a : age k (b::w)+pop k b=age (k+1) w := by
    rw [age,body,pop,age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
    congr 1
    cases b <;> simp [Bool.toNat] <;> omega
  rw [cost,←Nat.add_assoc,a,age,age,appended,Nat.add_right_comm (body w),
    Nat.mul_add (4^(k+1)) (body w+1),Nat.pow_add 4 (k+1),Nat.mul_assoc]

theorem digit (k : Nat) (w : Word) :
    age k w%4^(k+1)=4^k*(match w with | [] => 1 | b::_ => 2+b.toNat) := by
  rw [age,Nat.pow_succ,Nat.mul_mod_mul_left]
  cases w with
  | nil => rfl
  | cons b w =>
    rw [body]
    congr 1
    cases b <;> simp [Bool.toNat] <;> omega

theorem aligned {j k : Nat} (l : j≤k) (w : Word) : 4^j∣age k w :=
  Nat.dvd_trans (Nat.pow_dvd_pow 4 l) (Nat.dvd_mul_right ..)

theorem nonzero (k : Nat) (w : Word) : age k w%4^(k+1)≠0 := by
  rw [digit]
  apply Nat.ne_of_gt
  apply Nat.mul_pos (Nat.pow_pos (by decide))
  cases w <;> simp <;> omega

theorem position {j k : Nat} {u v : Word}
    (h : age j u%4^(k+v.length+1)=age k v%4^(k+v.length+1)) : j=k := by
  have s (r : Nat) (a : r≤k) : age j u%4^(r+1)=age k v%4^(r+1) := by
    have z : 4^(r+1)∣4^(k+v.length+1) := Nat.pow_dvd_pow 4 (by omega)
    rw [←Nat.mod_mod_of_dvd (age j u) z,h,Nat.mod_mod_of_dvd _ z]
  rcases Nat.lt_trichotomy j k with b|b|b
  · have g := s j (by omega)
    rw [Nat.mod_eq_zero_of_dvd (aligned b v)] at g
    exact False.elim (nonzero _ _ g)
  · exact b
  have g := s k (by omega)
  rw [Nat.mod_eq_zero_of_dvd (aligned b u)] at g
  exact False.elim (nonzero _ _ g.symm)

theorem tape (u v : Word) (h : (body u+1)%4^(v.length+1)=(body v+1)%4^(v.length+1)) : u=v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons b w =>
      change (body (b::w)+1)%4=1 at h
      rw [body] at h
      cases b <;> simp [Bool.toNat] at h <;> omega
  | cons b v ih =>
    rw [List.length_cons,Nat.pow_succ'] at h
    have g := congrArg (fun x : Nat => x%4) h
    dsimp only at g
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,body.eq_2] at g
    cases u with
    | nil =>
      rw [body] at g
      cases b <;> simp [Bool.toNat] at g <;> omega
    | cons a u =>
      rw [body] at g
      have e : a=b := by cases a <;> cases b <;> simp [Bool.toNat] at g ⊢ <;> omega
      subst a
      have q := congrArg (fun x : Nat => x/4) h
      dsimp only at q
      have d (w : Word) : (body (b::w)+1)/4=body w := by
        rw [body]
        cases b <;> simp [Bool.toNat] <;> omega
      rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,d,d] at q
      exact congrArg (List.cons b) (ih u (by rw [←Nat.mod_add_mod,q,Nat.mod_add_mod]))

theorem compare {j k : Nat} {u v : Word} :
    age j u%2^bits k v=age k v%2^bits k v ↔ j=k ∧ v=u := by
  rw [bits,Nat.pow_mul,show 2^2=4 by decide]
  constructor
  · intro h
    obtain rfl := position h
    rw [age,age,Nat.add_assoc j,Nat.pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
    exact ⟨rfl,(tape u v (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h)).symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Four
