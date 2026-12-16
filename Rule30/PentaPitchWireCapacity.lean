import Rule30.PentaPitchWireShape

/-! A residue of the shift index distinguishes all outgoing parts
at a common site. Two extra bits suffice on the reflected branch. -/
namespace Rule30.Penta.Pitch.Wire
set_option Elab.async false

def slot (D N : Nat) (n : Int) : Nat :=
  if n<↑(delay D N) then
    if ↑(delay D N)<2*n then stride D else stride D+1
  else offset D N n%stride D

variable {D : Nat}

theorem bounded (d : 3≤D) (N : Nat) (n : Int) : slot D N n<stride D+2 := by
  have a := Nat.mod_lt (offset D N n) (show 0<stride D by have := size d;omega)
  unfold slot;split
  · split <;> omega
  omega

theorem split18 (d : 3≤D) (u : Nat) :
    18*u/stride D=18*(u/stride D)+18*(u%stride D)/stride D := by
  have f := Nat.div_add_mod u (stride D)
  have e : 18*u=stride D*(18*(u/stride D))+18*(u%stride D) := by
    conv => lhs;rhs;rw [←f]
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm 18,Nat.mul_assoc]
  rw [e,Nat.mul_add_div (by have := size d;omega)]

theorem capacity (d : 3≤D) {N : Nat} {n m : Int}
    (a : site D N n=site D N m) (b : slot D N n=slot D N m) : n=m := by
  have p : 0<stride D := by have := size d;omega
  have c := Nat.mod_lt (offset D N n) p
  have q := Nat.mod_lt (offset D N m) p
  unfold site at a
  unfold slot at b
  by_cases u : n<↑(delay D N) <;> by_cases v : m<↑(delay D N) <;>
    simp only [u,v,if_true,if_false] at a b
  · split at b <;> split at b <;> omega
  · split at b <;> omega
  · split at b <;> omega
  rw [split18 d,split18 d (offset D N m),b] at a
  have r : offset D N n/stride D=offset D N m/stride D := by omega
  have g := Nat.div_add_mod (offset D N n) (stride D)
  rw [r,b,Nat.div_add_mod] at g
  unfold offset at g;omega

end Rule30.Penta.Pitch.Wire
