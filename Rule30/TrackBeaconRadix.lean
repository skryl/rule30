import Rule30.TrackBeaconResidue

/-! A word is an affine operation on the age of its suffix. Modulo a
fixed number there are only finitely many such operations. -/
namespace Rule30.TrackBeacon.Residue
set_option Elab.async false

def copies (u : Word) (n : Nat) := (List.replicate n u).flatten

theorem copies.succ (u : Word) (n : Nat) : copies u (n+1)=u++copies u n := by
  rw [copies,List.replicate_succ,List.flatten_cons];rfl

theorem add {a b c d m : Nat} (e : a%m=b%m) (g : c%m=d%m) : (a+c)%m=(b+d)%m := by
  rw [Nat.add_mod,Nat.add_mod b d,e,g]

theorem mul {a b c d m : Nat} (e : a%m=b%m) (g : c%m=d%m) : (a*c)%m=(b*d)%m := by
  rw [Nat.mul_mod,Nat.mul_mod b d,e,g]

structure Radix where
  digit : Bool → Nat
  base : Nat

namespace Radix
variable (r : Radix)

def apply : Word → Nat → Nat
  | [],t => t
  | b::u,t => r.digit b+r.base*apply u t

def slope (u : Word) := r.base^u.length

theorem affine (u : Word) (t : Nat) :
    r.apply u t=r.apply u 0+r.slope u*t := by
  induction u with
  | nil => simp [apply,slope]
  | cons b u ih =>
    rw [apply,ih,apply,Nat.mul_add,←Nat.add_assoc,slope,slope,List.length_cons,
      Nat.pow_succ',Nat.mul_assoc]

theorem join (u v : Word) (t : Nat) : r.apply (u++v) t=r.apply u (r.apply v t) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,apply,apply,ih]

def key (m : Nat) (u : Word) := (r.apply u 0%m)+m*(r.slope u%m)

variable {r} {u v : Word} {m x y : Nat}

theorem key_lt (r : Radix) (u : Word) (h : 0<m) : r.key m u<m*m := by
  have s := Nat.mod_lt (r.apply u 0) h
  have t := Nat.mul_le_mul_left m (Nat.mod_lt (r.slope u) h)
  rw [Nat.mul_succ] at t
  rw [key]
  omega

theorem key_iff (h : 0<m) : r.key m u=r.key m v ↔
    r.apply u 0%m=r.apply v 0%m ∧ r.slope u%m=r.slope v%m := by
  rw [key,key]
  constructor
  · intro e
    have t := congrArg (fun n => n%m) e
    dsimp only at t
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_mod] at t
    rw [t] at e
    exact ⟨t,Nat.eq_of_mul_eq_mul_left h (Nat.add_left_cancel e)⟩
  rintro ⟨e,d⟩
  rw [e,d]

theorem congr (h : 0<m) (g : r.key m u=r.key m v) (e : x%m=y%m) :
    r.apply u x%m=r.apply v y%m := by
  obtain ⟨a,b⟩ := (key_iff h).mp g
  rw [affine,affine r v y]
  exact add a (mul b e)

theorem prepend (w : Word) (h : 0<m) (g : r.key m u=r.key m v) :
    r.key m (w++u)=r.key m (w++v) := by
  obtain ⟨a,b⟩ := (key_iff h).mp g
  rw [key_iff h,join,join]
  constructor
  · exact congr h rfl a
  rw [slope,slope,List.length_append,List.length_append,Nat.pow_add,Nat.pow_add]
  exact mul rfl b

theorem cycle (r : Radix) (u : Word) (h : 0<m) :
    Repeats (fun j => r.key m (copies u (2^j-1))) := by
  apply twice (f:=fun n => r.key m (copies u n))
  apply eventual _ (m*m) (fun _ => key_lt _ _ h)
  intro x y e
  dsimp only at e ⊢
  rw [copies.succ,copies.succ]
  exact prepend _ h e

theorem sandwich (a b c : Word) (t : Nat) (h : 0<m) (e : r.key m u=r.key m v) :
    r.apply (a++u++b++u++c) t%m=r.apply (a++v++b++v++c) t%m := by
  simp only [join]
  exact congr h rfl (congr h e (congr h rfl (congr h e rfl)))

end Radix
end Rule30.TrackBeacon.Residue
