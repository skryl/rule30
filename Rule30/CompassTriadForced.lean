import Rule30.CompassTriadRepeat

/-!
If one productive color has mixed child residues, its unique
legal phase forces a choice. At that phase, starting with the
other color would force three consecutive copies of the other
color. The third would make a mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

variable {T : Table} {a b p q r i : P} {w u z : Word} {n m : Nat}
  {x : State} {f : P → P}

def pick (T : Table) (a b p : P) :=
  if (2:P)∈child T p a then b else a

def Follows (T : Table) (f : P → P) : P → Word → Prop
  | _, [] => True
  | p, i::w => i=f p ∧ Follows T f (p+T.move i) w

theorem twiceMove (p d : P) (u : d≠0) : p+d+d≠p := by decide +revert

theorem force (v : Active a b) (h : Mixed (T.rule a))
    (d : T.move b≠0) (l : T.rule b≠[])
    (c : Clear (i::w)) (s : Clear (out T p (i::w))) (len : 2≤w.length) :
    i=pick T a b p := by
  rcases w with _|⟨j,_|⟨k,w⟩⟩
  · simp at len
  · simp at len
  rw [one,one,one] at c
  have g := s
  rw [out,joined,out,joined,out,joined] at s
  unfold pick
  split
  · rename_i e
    exact (choose _ _ _ v c.1).resolve_left (by rintro rfl;exact s.1 e)
  rename_i e
  rcases choose _ _ _ v c.1 with u|u
  · exact u
  subst i
  have t : j=b := (choose _ _ _ v c.2.1).resolve_left (by
    rintro rfl
    exact different _ _ d (unique h e s.2.1))
  subst j
  have y : k=b := (choose _ _ _ v c.2.2.1).resolve_left (by
    rintro rfl
    exact twiceMove _ _ d (unique h s.2.2.1 e))
  subst k
  exact False.elim (triple d l _ _ g)

theorem follows (v : Active a b) (h : Mixed (T.rule a))
    (d : T.move b≠0) (l : T.rule b≠[])
    (c : Clear (u++w)) (s : Clear (out T p (u++w))) (len : 2≤w.length) :
    Follows T (pick T a b) p u := by
  induction u generalizing p with
  | nil => trivial
  | cons i u ih =>
    rw [List.cons_append] at c s
    rw [Follows]
    refine ⟨force v h d l c s (by rw [List.length_append];omega),?_⟩
    rw [one] at c
    rw [out,joined] at s
    exact ih c.2 s.2

theorem appendHistory (T : Table) (x : State) (m n : Nat) :
    History T x (m+n)=History T x m ++ History T (iterateSource (step T) x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,History,History,List.append_assoc,ih]
    rfl

theorem observed (v : Active a b) (h : Mixed (T.rule a))
    (d : T.move b≠0) (l : T.rule b≠[])
    (g : First T x n) (s : m+3≤n) :
    Follows T (pick T a b) x.1 (History T x m) := by
  have u := g.before (by omega : m≤n)
  have c := g.clear (by omega : m+2≤n)
  have r : Clear (out T x.1 (History T x (m+2))) := by
    rw [spread]
    cases n with
    | zero => omega
    | succ n =>
      rw [First] at g
      exact g.2.clear (by omega)
  rw [appendHistory] at c r
  exact follows v h d l c r (u.enough (by omega))

end Rule30.Rotor.Front.Pair.Compass.Triad
