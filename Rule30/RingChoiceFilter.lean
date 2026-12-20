import Rule30.RingChoiceLane

/-!
Suppose a free data word x comes with an uncontrolled neighbor y(x).
Some reference word z agrees with the neighbor on every low data bit
for a large subfamily of inputs. A high data bit puts no constraint
on the neighbor. This is exactly the freedom an OR gate leaves.
-/
namespace Rule30.RingChoice.Filter
set_option Elab.async false
set_option maxHeartbeats 2600000

def Accept (x y z : Word) : Prop :=
  ∀ i : Nat, x[i]?=some false → y[i]?=z[i]?

def total : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | n+1, f => total n (fun w => f (false::w)) + total n (fun w => f (true::w))

variable {x y z : Word} {n : Nat}

theorem cons (a b c : Bool) :
    Accept (a::x) (b::y) (c::z) ↔ (a=false → b=c) ∧ Accept x y z := by
  constructor
  · intro h
    exact ⟨fun f => by simpa using h 0 (by simp [f]),
      fun i l => by simpa using h (i+1) (by simpa using l)⟩
  rintro ⟨h,r⟩ i l
  cases i with
  | zero => simp [h (by simpa using l)]
  | succ i => simpa using r i (by simpa using l)

theorem plus (n : Nat) (f g : Word → Nat) :
    total n (fun w => f w+g w)=total n f+total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih,ih,Nat.add_add_add_comm]

theorem exchange (n m : Nat) (f : Word → Word → Nat) :
    total n (fun x => total m (f x))=total m (fun z => total n (fun x => f x z)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total,ih (fun x => f (false::x)),ih (fun x => f (true::x)),←plus]
    rfl

theorem scaled (n b : Nat) (f : Word → Nat) :
    total n (fun w => f w*b)=total n f*b := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [total,total,ih,ih,Nat.add_mul]

theorem bound {f : Word → Nat} {b : Nat} (l : ∀w : Word, w.length=n → f w≤b) :
    total n f≤2^n*b := by
  induction n generalizing f with
  | zero => simpa [total] using l [] rfl
  | succ n ih =>
    have a (c : Bool) := ih (f:=fun w => f (c::w)) (fun w t => l _ (by simp [t]))
    rw [total,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_two]
    exact Nat.add_le_add (a false) (a true)

open Classical in
theorem exactCount (n : Nat) (f : Family) :
    total n (fun w => if f w then 1 else 0)=mass n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [total,mass,←ih,←ih]; rfl

open Classical in
theorem count (a : x.length=n) (b : y.length=n) :
    total n (fun z => if Accept x y z then 1 else 0)=2^pop x := by
  induction n generalizing x y with
  | zero =>
    have e := List.length_eq_zero_iff.mp a
    have h : Accept x y [] := by simp [e,Accept]
    rw [total,if_pos h,e];rfl
  | succ n ih =>
    obtain ⟨u,x,rfl⟩ := List.exists_cons_of_ne_nil (show x≠[] by intro e;simp [e] at a)
    obtain ⟨v,y,rfl⟩ := List.exists_cons_of_ne_nil (show y≠[] by intro e;simp [e] at b)
    have h := ih (x:=x) (y:=y) (by simpa using a) (by simpa using b)
    have z : total n (fun _ => 0)=0 := Nat.eq_zero_of_le_zero
      (by simpa using (bound (n:=n) (f:=fun _ => 0) (b:=0) (by simp)))
    rw [total]
    cases u <;> cases v <;> simp [cons,h,z,pop,Nat.pow_succ,Nat.mul_two]

theorem weight (n : Nat) : total n (fun x => 2^pop x)=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total]
    simp only [pop,List.count_cons_self,List.count_cons_of_ne (by decide : false≠true),Nat.pow_succ]
    unfold pop at ih
    rw [scaled,ih]
    omega

def viable (f : Word → Word) (z : Word) : Family := fun x => Accept x (f x) z

theorem pairs (f : Word → Word) (l : ∀ x : Word,x.length=n → (f x).length=n) :
    total n (fun z => mass n (viable f z))=3^n := by
  classical
  have ext (n : Nat) (u v : Word → Nat) (h : ∀ x : Word,x.length=n → u x=v x) :
      total n u=total n v := by
    induction n generalizing u v with
    | zero => exact h [] rfl
    | succ n ih =>
      rw [total,total]
      exact congr (congrArg Nat.add (ih _ _ (fun _ e => h _ (by simp [e]))))
        (ih _ _ (fun _ e => h _ (by simp [e])))
  simp only [←exactCount,viable]
  rw [exchange n n (fun z x => if Accept x (f x) z then 1 else 0),←weight]
  exact ext _ _ _ (fun x e => count e (l x e))

theorem useful (k : Nat) (p : 0<k) (f : Word → Word)
    (l : ∀x : Word,x.length=16*k → (f x).length=16*k) :
    ∃ z m : Word,z.length=16*k ∧ m.length=16*k ∧ 2*k≤pop m ∧ Full (viable f z) m := by
  apply Classical.byContradiction
  intro e
  have s (z : Word) (a : z.length=16*k) : Small (viable f z) (16*k) (2*k) :=
    fun m b c d => e ⟨z,m,a,b,c,d⟩
  have v := bound (n:=16*k) (fun z a => weighted (s z a))
  rw [scaled,pairs f l,←Nat.mul_pow,←Nat.mul_assoc,←Nat.mul_pow,
    Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow] at v
  exact (Nat.not_lt_of_ge v) (Nat.pow_lt_pow_left (by decide) (by omega))

end Rule30.RingChoice.Filter
