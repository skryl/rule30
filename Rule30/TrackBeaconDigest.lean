import Rule30.TrackBeaconOrder

/-! Any finite monoid summary of the original tape can join the
phase and eastern movie at no cost to the counterexample. -/
namespace Rule30.TrackBeacon.Residue
set_option Elab.async false

structure Digest where
  value : Word → Nat
  bound : Nat
  small : ∀u,value u<bound
  concat : ∀{u v a b},value u=value v → value a=value b → value (u++a)=value (v++b)

namespace Digest

theorem concat_radix (r : Radix) {m : Nat} (h : 0<m) {u v a b : Word}
    (e : r.key m u=r.key m v) (f : r.key m a=r.key m b) :
    r.key m (u++a)=r.key m (v++b) := by
  rw [Radix.key_iff h,Radix.join,Radix.join]
  obtain ⟨l,g⟩ := (Radix.key_iff h).mp f
  constructor
  · exact Radix.congr h e l
  rw [Radix.slope,Radix.slope,List.length_append,List.length_append,Nat.pow_add,Nat.pow_add]
  exact mul ((Radix.key_iff h).mp e).2 g

def positional (r : Radix) {m : Nat} (h : 0<m) : Digest :=
  ⟨r.key m,m*m,fun u => Radix.key_lt _ u h,concat_radix r h⟩

variable (d g : Digest) {u v : Word}

def combine (w : Word) := d.value w+d.bound*g.value w

theorem pair : d.combine g u=d.combine g v ↔ d.value u=d.value v ∧ g.value u=g.value v := by
  rw [combine,combine]
  constructor
  · intro e
    have a := congrArg (fun n => n%d.bound) e
    dsimp only at a
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (d.small u),Nat.mod_eq_of_lt (d.small v)] at a
    rw [a] at e
    exact ⟨a,Nat.eq_of_mul_eq_mul_left (by have := d.small u;omega) (Nat.add_left_cancel e)⟩
  rintro ⟨a,b⟩
  rw [a,b]

def both : Digest where
  value := d.combine g
  bound := d.bound*g.bound
  small w := by
    have a := d.small w
    have b := Nat.mul_le_mul_left d.bound (g.small w)
    rw [Nat.mul_succ] at b
    rw [combine]
    omega
  concat := by
    intro a b c f x y
    rw [pair] at x y ⊢
    exact ⟨d.concat x.1 y.1,g.concat x.2 y.2⟩

theorem cycle (w : Word) : Repeats (fun j => d.value (copies w (2^j-1))) := by
  apply twice (f:=fun n => d.value (copies w n))
  apply eventual _ d.bound (fun _ => d.small _)
  intro x y e
  dsimp only at e ⊢
  rw [copies.succ,copies.succ]
  exact d.concat rfl e

theorem swapped (X Y : Word) (T : Nat) :
    ∃x y,T<x ∧ x<y ∧ ∀A B C,
      d.value (banks X Y A B C x y)=d.value (banks X Y A B C y x) := by
  obtain ⟨a,p,b,r⟩ := d.cycle X
  obtain ⟨c,q,e,f⟩ := d.cycle Y
  let x := a+c+T+1
  let y := x+p*q
  have lt : x<y := Nat.lt_add_of_pos_right (Nat.mul_pos b e)
  refine ⟨x,y,by unfold x;omega,lt,?_⟩
  intro A B C
  have t : d.value (blocks X Y x y)=d.value (blocks X Y y x) :=
    d.concat (r x y (by unfold x;omega) (by unfold x at *;omega)
      (Nat.add_mul_mod_self_left _ _ _).symm)
      (f y x (by unfold x at *;omega) (by unfold x;omega)
        (by unfold y;rw [Nat.mul_comm p q,Nat.add_mul_mod_self_left]))
  exact d.concat (d.concat (d.concat (d.concat rfl t) rfl) t) rfl

end Digest
end Rule30.TrackBeacon.Residue
