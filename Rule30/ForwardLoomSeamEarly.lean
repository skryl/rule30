import Rule30.ForwardLoomSeamOpposite

/-! A finite obstruction before the first alarm on either input. -/
namespace Rule30.ForwardLoom.Strip
open Seam

variable {x y : Row} {a : Int} {d n p c : Nat}

theorem at_two (g : 0<d) (v : c≤p) (s : Nat)
    (a₀ : 2≤a) (l : a+↑s≤↑(n*d : Nat)) (w : 2+s%p≤s/p*c)
    (f : LeftOf x y 0) (b : Stock x a d n p c) (h : Stock y a d n p c) :
    run x s 2=run y s 2 := by
  have z : s/p*p+s%p=s := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have k := indistinguishable g v (s/p) (s%p) 2
    (by omega) (by omega) (by omega) (by omega) f b h
  rw [z] at k
  exact k

theorem phase_barrier {k j r m l : Nat} (h : j+r≤m)
    (g : 0<d) (v : c≤p) (a₀ : 2≤a)
    (length : a+↑(40*r+15:Nat)≤↑(n*d:Nat))
    (front : 2+(40*r+15)%p≤(40*r+15)/p*c) :
    let x := run (seed (laterInput k m l)) (contact k j)
    ¬(Stock x a d n p c ∧ Stock (changeOne x) a d n p c) := by
  dsimp only
  rintro ⟨b,t⟩
  obtain ⟨z,w⟩ := opposite (k:=k) (l:=l) h
  have f := at_two g v _ a₀ length front
    (by intro i f;rw [changeOne,if_neg (by omega)]) b t
  exact Bool.false_ne_true (w.symm.trans (f.symm.trans z))

theorem fast (p t : Nat) (h : 0<p) (l : 2*p≤t) :
    2+t%p≤t/p*p := by
  have u : 2≤t/p := (Nat.le_div_iff_mul_le h).mpr l
  have v := Nat.mul_le_mul_right p u
  have w := Nat.mod_lt t h
  omega

theorem eventual (p c t : Nat) (h : 0<c) (v : c≤p) (l : (p+1)*p≤t) :
    2+t%p≤t/p*c := by
  have q : 0<p := by omega
  have z := Nat.mod_lt t q
  have k : p+1≤t/p := (Nat.le_div_iff_mul_le q).mpr l
  have j := Nat.mul_le_mul_left (t/p) h
  omega

end Rule30.ForwardLoom.Strip
