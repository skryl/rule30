import Rule30.QuickIslandsPersistence

/-! A routing table can shrink the width when the next phase
needs fewer protected cells. The bit just outside the protected
width remains free at every tick. -/
namespace Rule30.Quick.Islands.Ring

structure Mask where
  width : Nat
  box : Lifetime.Box

abbrev Mask.Holds (s : Mask) (x : Nat) :=
  ∃ i : Fin s.box.size,x%2^s.width=s.box.get i.val

def entry (w x : Nat) (b : Bool) := if b then x+2^w else x

abbrev Pass (q : Decade.Pair) (s d : Mask) (route : Nat) :=
  5≤s.width ∧ d.width≤s.width ∧ ∀ i : Fin s.box.size,
    Decade.Matches q (s.box.get i.val) ∧ ∀ b : Bool,
      let j := Lifetime.index route (2*i.val+b.toNat)
      j<d.box.size ∧
      Watched.tick q.1 (entry s.width (s.box.get i.val) b)%2^d.width=d.box.get j

private theorem append (x n : Nat) :
    ∃ b : Bool,x%2^(n+1)=entry n (x%2^n) b := by
  have a : x%2^(n+1)%2^n=x%2^n :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))
  have m := Nat.mod_lt x (Nat.two_pow_pos (n+1))
  rw [Nat.pow_succ] at m
  by_cases h : x%2^(n+1)<2^n
  · rw [Nat.mod_eq_of_lt h] at a
    exact ⟨false,a⟩
  rw [Nat.mod_eq_sub_mod (by omega : 2^n≤x%2^(n+1)),Nat.mod_eq_of_lt (by omega)] at a
  exact ⟨true,by change x%2^(n+1)=x%2^n+2^n;omega⟩

theorem advance {s d : Mask} {q : Decade.Pair} {r x : Nat}
    (g : s.Holds x) (h : Pass q s d r) :
    Decade.Matches q x ∧ d.Holds (Watched.tick q.1 x) := by
  obtain ⟨i,e⟩ := g
  obtain ⟨m,l,p⟩ := h
  constructor
  · rw [Decade.Matches,Agree.truncate x s.width 0 (by omega),e]
    exact (p i).1
  obtain ⟨b,a⟩ := append x s.width
  have u := (p i).2 b
  refine ⟨⟨_,u.1⟩,?_⟩
  have j : Agree x (x%2^(s.width+1)) (d.width+1) :=
    fun i k => Agree.truncate _ _ i (by omega)
  rw [Twenty.equal_mod (j.tick q.1),a,e]
  exact u.2

end Rule30.Quick.Islands.Ring
