import Rule30.CompassTriadForced

/-!
When long legal histories determine the next color from the
phase alone, a pair of phases tests that the forced stream is
closed under production. Nine consecutive tests suffice.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

abbrev Pair := P × P

def ends (T : Table) (x : State) : Pair := (x.1,(step T x).1)

def gate (T : Table) (f : P → P) (x : Pair) :=
  Follows T f x.2 (child T x.1 (f x.1))

def drive (T : Table) (f : P → P) (x : Pair) : Pair :=
  (x.1+T.move (f x.1),finish T x.2 (child T x.1 (f x.1)))

def full (T : Table) (f : P → P) (z : Pair) :=
  ∀ i, gate T f (iterateSource (drive T f) z i)

variable {T : Table} {a b p q : P} {w u : Word} {n : Nat}
  {x : State} {f : P → P}

theorem Follows.join (T : Table) (f : P → P) (p : P) (w u : Word) :
    Follows T f p (w++u) ↔ Follows T f p w ∧ Follows T f (finish T p w) u := by
  induction w generalizing p with
  | nil => simp [Follows,finish]
  | cons i w ih =>
    rw [List.cons_append,Follows,Follows,finish,ih,and_assoc]

theorem Follows.ok (k : Follows T f p w) (y : ∀ p, f p≠2) : Clear w := by
  induction w generalizing p with
  | nil => exact blank
  | cons i w ih =>
    rw [Follows] at k
    exact one.mpr ⟨k.1.symm ▸ y p,ih k.2⟩

theorem learn (v : Follows T f p w) (h : Follows T f q (out T p w))
    (i : Nat) (hi : i<w.length) :
    gate T f (iterateSource (drive T f) (p,q) i) := by
  induction w generalizing p q i with
  | nil => simp at hi
  | cons a w ih =>
    rw [Follows] at v
    rw [out,Follows.join] at h
    cases i with
    | zero =>
      change Follows T f q (child T p (f p))
      rw [←v.1]
      exact h.1
    | succ i =>
      rw [iterateSource]
      change gate T f (iterateSource _ (p+T.move (f p),finish T q (child T p (f p))) i)
      rw [←v.1]
      exact ih v.2 h.2 i (by simpa using hi)

theorem retain (v : Follows T f p w) (h : full T f (p,q)) :
    Follows T f q (out T p w) ∧ full T f (finish T p w,finish T q (out T p w)) := by
  induction w generalizing p q with
  | nil => exact ⟨trivial,h⟩
  | cons a w ih =>
    rw [Follows] at v
    have g : Follows T f q (child T p a) := by rw [v.1];exact h 0
    have d : full T f (p+T.move a,finish T q (child T p a)) := by
      rw [v.1]
      exact fun i => h (i+1)
    have k := ih v.2 d
    rw [out,Follows.join,finish,finishJoin]
    exact ⟨⟨g,k.1⟩,k.2⟩

def pairCode (z : Pair) := z.1.val+3*z.2.val

theorem complete (v : Follows T f p w) (h : Follows T f q (out T p w))
    (l : 9≤w.length) : full T f (p,q) := by
  apply finiteTest pairCode 9 _ _ (gate T f)
  · exact fun i hi => learn v h _ (by omega)
  · intro z;unfold pairCode;omega
  intro z y
  rcases z with ⟨z,w⟩
  rcases y with ⟨y,x⟩
  revert z w y x
  decide

theorem closed (y : ∀ p, f p≠2) (c : Follows T f x.1 x.2) (h : full T f (ends T x))
    (k : First T x n) : False := by
  let I := fun s : State => Follows T f s.1 s.2 ∧ full T f (ends T s)
  apply avoid I _ ⟨c,h⟩ k
  exact fun _ g => ⟨g.1.ok y,retain g.1 g.2⟩

theorem mixture (v : Active a b) (h : Mixed (T.rule a))
    (d : T.move b≠0) (l : T.rule b≠[]) (g : First T x n) : n≤12 := by
  by_cases k : 12<n
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+13 := ⟨n-13,by omega⟩
    have first := observed v h d l g (by omega : 9+3≤m+13)
    have t := g
    rw [First] at t
    have second := observed v h d l t.2 (by omega : 9+3≤m+12)
    rw [←spread] at second
    have run := complete first second (g.enough (by omega))
    rw [History,Follows.join] at first
    have y (p : P) : pick T a b p≠2 := by
      unfold pick;split
      · exact v.2.1
      exact v.1
    exact False.elim (closed y first.1 run g)
  omega

end Rule30.Rotor.Front.Pair.Compass.Triad
