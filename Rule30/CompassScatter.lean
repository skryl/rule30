import Rule30.CompassMembership

/-!
Insertion and removal of low bits in every member of a set.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Cases

variable {s x n i k p : Nat}

theorem Mem.open (h : Mem s (hole x (i+1))) (hi : i<n) (hx : x<2^n) :
    Mem (openAt s (n+1) i) (hole x i) := by
  apply Mem.band _ (by omega) (hole_lt hx i) (hole_bit x i)
  rcases hole_step x i with e|e
  · rw [e];exact h.left _
  rw [e];exact (h.up _).right _

theorem Mem.close (h : Mem s (hole x i)) (hi : i<n) (hx : x<2^n) :
    Mem (closeAt s (n+1) i) (hole x (i+1)) := by
  apply Mem.band _ (by omega) (hole_lt hx _) (hole_bit x _)
  rcases hole_step x i with e|e
  · rw [e] at h;exact h.left _
  rw [e] at h;exact h.down.right _

theorem Mem.spread (h : Mem s x) (hx : x<2^n) :
    Mem (Cases.spread s n n) (2*x) := by
  have a (i : Nat) (le : i≤n) : Mem (Cases.spread s n i) (hole x (n-i)) := by
    induction i with
    | zero => rw [Nat.sub_zero,hole_start hx];exact h
    | succ i ih =>
      have r := ih (by omega)
      rw [show n-i=n-(i+1)+1 by omega] at r
      rw [Cases.spread,show n-1-i=n-(i+1) by omega]
      exact r.open (by omega) hx
  have e := a n (Nat.le_refl _)
  rwa [Nat.sub_self,hole_end] at e

theorem Mem.gather (h : Mem s x) (hx : x<2^(n+1)) :
    Mem (Cases.gather s n n) (x/2) := by
  have m : x/2<2^n := by rw [Nat.pow_succ] at hx;omega
  have a (i : Nat) (le : i≤n) : Mem (Cases.gather s n i) (hole (x/2) i) := by
    induction i with
    | zero =>
      apply Mem.band _ (by omega) (hole_lt m _) (hole_bit _ _)
      rw [hole_end]
      by_cases q : 2*(x/2)=x
      · rw [q];exact h.left _
      exact (Mem.down (k:=1) (x:=2*(x/2)) (s:=s) (by rw [show 2*(x/2)+1=x by omega];exact h)).right _
    | succ i ih =>
      exact (ih (by omega)).close (by omega) m
  have e := a n (Nat.le_refl _)
  rwa [hole_start m] at e

theorem Mem.push (h : Mem s x) (hx : x<2^n) (hp : p<4) :
    Mem (Cases.push s n p) (4*x+p) := by
  have m := ((h.spread hx).up (p/2)).spread (n:=n+1) (by rw [Nat.pow_succ];omega)
  rw [Cases.push,show 4*x+p=2*(2*x+p/2)+p%2 by omega]
  exact m.up _

theorem Mem.trim (h : Mem s x) (hx : x<2^n) (le : k≤n) :
    Mem (Cases.trim s n k) (x>>>k) ∧ x>>>k<2^(n-k) := by
  induction k with
  | zero => simpa [Cases.trim] using And.intro h hx
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at b
    rw [Cases.trim,show n-1-k=n-(k+1) by omega,Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow _ 1,show 2^1=2 by decide]
    exact ⟨a.gather b,by rw [Nat.pow_succ] at b;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Cases
