import Rule30.QuickIslandsRingMask

/-! A finite table can specify up to 35 protected bits. Both
choices of the adjacent bit must route to a successor word. -/
namespace Rule30.Quick.Stop

structure Box where
  width : Nat
  size : Nat
  bits : Nat

def Box.get (s : Box) (i : Nat) := (s.bits >>> (35*i)) % 34359738368

abbrev Box.Holds (s : Box) (x : Nat) :=
  ∃ i : Fin s.size,x%2^s.width=s.get i.val

def entry (w x : Nat) (b : Bool) := if b then x+2^w else x

abbrev Pass (q : Decade.Pair) (s d : Box) (route : Nat) :=
  3≤s.width ∧ d.width≤s.width ∧ ∀ i : Fin s.size,
    Decade.Matches q (s.get i.val) ∧ ∀ b : Bool,
      let j := Lifetime.index route (2*i.val+b.toNat)
      j<d.size ∧ Watched.tick q.1 (entry s.width (s.get i.val) b)%2^d.width=d.get j

theorem append (x n : Nat) :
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

theorem advance {s d : Box} {q : Decade.Pair} {r x : Nat}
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

end Rule30.Quick.Stop
