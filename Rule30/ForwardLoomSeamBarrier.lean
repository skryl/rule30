import Rule30.ForwardLoomSeamReturn
import Rule30.ForwardLoomSeamScope

/-! Once the forced observation lies west of a local change,
two runs cannot give different reports while both continue
to preserve the sampled strip. -/
namespace Rule30.ForwardLoom.Strip
open Seam

variable {x y : Row} {a b : Int} {d n p c : Nat}

theorem indistinguishable (g : 0<d) (v : c≤p)
    (j r : Nat) (i : Int) (e : j*p+r≤n*d) (l : a+↑(j*p+r : Nat)≤i+↑(n*d : Nat))
    (u : i≤a+↑d) (w : i-↑(j*c:Nat)+↑r≤b) (f : LeftOf x y b)
    (m : Stock x a d n p c) (o : Stock y a d n p c) :
    run x (j*p+r) i=run y (j*p+r) i := by
  rw [m.back g v j r _ e l u,o.back g v j r _ e l u]
  exact f.propagate r _ (by omega)

theorem at_head (g : 0<d) (s : Nat)
    (a₀ : 0≤a) (l : a+↑s≤↑(n*d : Nat)) (w : ↑(s%p : Nat)≤↑(s/p*c : Nat))
    (h : c≤p) (f : LeftOf x y 0)
    (m : Stock x a d n p c) (o : Stock y a d n p c) :
    run x s 0=run y s 0 := by
  have z : s/p*p+s%p=s := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have k := indistinguishable g h (s/p) (s%p) 0
    (by omega) (by omega) (by omega) (by omega) f m o
  rw [z] at k
  exact k

theorem ballistic (g : 0<d) (v : 0<p) (s : Nat)
    (a₀ : 0≤a) (l : a+↑s≤↑(n*d : Nat)) (w : p≤s) (f : LeftOf x y 0)
    (m : Stock x a d n p p) (o : Stock y a d n p p) :
    run x s 0=run y s 0 := by
  have z : 1≤s/p := (Nat.le_div_iff_mul_le v).mpr (by simpa using w)
  have r : 1*p≤s/p*p := Nat.mul_le_mul_right p z
  exact at_head g s a₀ l (by have := Nat.mod_lt s v;omega) (Nat.le_refl p) f m o

end Rule30.ForwardLoom.Strip
