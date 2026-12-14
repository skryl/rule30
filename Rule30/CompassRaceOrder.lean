import Rule30.CompassRaceWin

/-!
A candidate whose sum reaches the next full multiple wins. The
other contacts all occur before the following multiple, because
each smaller power of two divides the gap to that deadline.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Queue (Panel)

theorem lesser {r b n h : Nat} (a : 0<n) (z : n<2^h) (p : b<2^h)
    (d : 2^h ∣ r+b) (e : n≠b) :
    ∃ i m : Nat, r+n=2^i*(2*m+1) ∧ i<h ∧ n+2^i≤b+2^h := by
  let i := Gray.index (r+n-1)
  obtain ⟨m,k⟩ := Gray.boundary (r+n-1)
  rw [Nat.sub_add_cancel (by omega)] at k
  have u : 2^i ∣ r+n := ⟨_,k⟩
  have f : i<h := by
    by_cases t : h≤i
    · have v := Nat.dvd_trans (Nat.pow_dvd_pow 2 t) u
      by_cases l : n<b
      · have := Nat.le_of_dvd (show 0<r+b-(r+n) by omega) (Nat.dvd_sub d v)
        omega
      have := Nat.le_of_dvd (show 0<r+n-(r+b) by omega) (Nat.dvd_sub v d)
      omega
    omega
  have bnd : 2^i ∣ r+b+2^h :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt f)) (Nat.dvd_add d (Nat.dvd_refl _))
  have := Nat.le_of_dvd (show 0<r+b+2^h-(r+n) by omega) (Nat.dvd_sub bnd u)
  exact ⟨i,m,k,f,by omega⟩

theorem wins {q : Panel} {x : Row} {r k b h m : Nat} {cs : List Nat}
    (a : Signal q x (2^k*r)) (range : ∀ n∈cs, 0<n ∧ n<2^h)
    (p : b∈cs) (e : r+b=2^h*(2*m+1)) :
    Win x q.source (unit q k) cs b ∧
      Ready x q.source (unit q k) cs (unit q k*(b+2^h)) := by
  have lead := trace a e
  have other (n : Nat) (u : n∈cs) (v : n≠b) :
      ∃ i, Leg x q.source (unit q k) n (q.distance (k+i)) ∧
        i<h ∧ n+2^i≤b+2^h := by
    obtain ⟨g,f⟩ := range n u
    obtain ⟨i,l,t,z,w⟩ := lesser g f (range _ p).2 (by rw [e];exact Nat.dvd_mul_right ..) v
    exact ⟨i,trace a t,z,w⟩
  constructor
  · refine ⟨p,_,lead,?_⟩
    intro n u v
    obtain ⟨i,g,z,_⟩ := other n u v
    exact ⟨_,g,farther q (by omega)⟩
  intro n u
  by_cases v : n=b
  · subst n;exact ⟨_,lead,speed ..⟩
  obtain ⟨i,g,_,z⟩ := other n u v
  exact ⟨_,g,Nat.lt_of_lt_of_le (speed ..) (Nat.mul_le_mul_left _ z)⟩

end Rule30.Rotor.Front.Pair.Compass.Race
