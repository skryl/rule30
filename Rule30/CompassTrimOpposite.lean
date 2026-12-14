import Rule30.CompassTrimUniform

/-!
With unequal nonzero increments and singleton rules, two legal
successive colors, their children and grandchildren force the
first color given the pair of incoming phases.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
def probe (T : Table) (p q i : P) :=
  let w := child T p i
  !(w.contains 2) && !((out T q w).contains 2) &&
    trial T (p+T.move i) (finish T q w) 1

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
theorem options (d e : Fin 2) (r s p q : P) (h : d≠e) :
    let S := tiny d e r s 0 0
    ¬(probe S p q 0=true ∧ probe S p q 1=true) := by
  decide +revert +kernel

variable {T S : Table} {p q i j : P} {x y : State} {m n : Nat}
  {u v w z : Word}

theorem canonical (s : Single T) (l : Lively T) (u : T.move 0≠T.move 1) :
    ∃ d e r f, d≠e ∧ Fits T (tiny d e r f 0 0) := by
  have d0 : (T.move 0).val≠0 := fun e => (l 0 (by decide)).1 (Fin.ext e)
  have d1 : (T.move 1).val≠0 := fun e => (l 1 (by decide)).1 (Fin.ext e)
  let d : Fin 2 := ⟨(T.move 0).val-1,by omega⟩
  let e : Fin 2 := ⟨(T.move 1).val-1,by omega⟩
  obtain ⟨r,h0⟩ := List.length_eq_one_iff.mp (s 0 (by decide))
  obtain ⟨f,h1⟩ := List.length_eq_one_iff.mp (s 1 (by decide))
  refine ⟨d,e,r,f,?_,?_⟩
  · intro h
    apply u
    have := congrArg Fin.val h
    simp only [d,e] at this
    apply Fin.ext;omega
  intro i hi
  rcases choose 0 1 i (by unfold Active;decide) hi with rfl|rfl
  · simp only [tiny,if_true,h0]
    exact ⟨Fin.ext (by simp only [d,Fin.val_succ];omega),rfl⟩
  simp only [tiny,if_neg (by decide : (1:P)≠0),h1]
  exact ⟨Fin.ext (by simp only [e,Fin.val_succ];omega),rfl⟩

theorem measure (c : Clear (i::w)) (h : Clear (out T p (i::w)))
    (g : Clear (out T q (out T p (i::w)))) (m : 1≤w.length) :
    probe T p q i=true := by
  rw [one] at c
  rw [out,joined] at h
  rw [out,outJoin,joined] at g
  have f := test c.2 h.2 g.2 m
  have y := h.1
  have z := g.1
  unfold Clear at y z
  simp [probe,f,y,z]

def Unique (S : Table) := ∀ p q, ¬(probe S p q 0=true ∧ probe S p q 1=true)

theorem read (h : Unique T) (m : i≠2) (n : j≠2)
    (a : probe T p q i=true) (b : probe T p q j=true) : i=j := by
  have u : Active 0 1 := by unfold Active;decide
  rcases choose _ _ _ u m with rfl|rfl <;> rcases choose _ _ _ u n with rfl|rfl
  · rfl
  · exact False.elim (h _ _ ⟨a,b⟩)
  · exact False.elim (h _ _ ⟨b,a⟩)
  rfl

def Safe (T : Table) (p q : P) (w : Word) :=
  Clear w ∧ Clear (out T p w) ∧ Clear (out T q (out T p w))

theorem fit (s : Fits T S) (k : Safe T p q w) : Safe S p q w := by
  obtain ⟨c,a,b⟩ := k
  rw [(copy s c p).2] at a b
  rw [(copy s a q).2] at b
  exact ⟨c,a,b⟩

theorem Safe.tail (a : Safe T p q (i::w)) :
    Safe T (p+T.move i) (finish T q (child T p i)) w := by
  obtain ⟨c,b,d⟩ := a
  rw [out,joined] at b
  rw [out,outJoin,joined] at d
  exact ⟨(one.mp c).2,b.2,d.2⟩

theorem sameWord (h : Unique T) (a : Safe T p q (u++w)) (b : Safe T p q (v++z))
    (e : u.length=v.length) (f : 1≤w.length) (g : 1≤z.length) : u=v := by
  induction u generalizing p q v with
  | nil => cases v with
    | nil => rfl
    | cons _ _ => simp at e
  | cons i u ih =>
    rcases v with _|⟨j,v⟩
    · simp at e
    rw [List.cons_append] at a b
    have r := measure a.1 a.2.1 a.2.2 (by rw [List.length_append];omega)
    have t := measure b.1 b.2.1 b.2.2 (by rw [List.length_append];omega)
    have eq := read h (one.mp a.1).1 (one.mp b.1).1 r t
    subst j
    have y := ih a.tail b.tail (by simpa using e)
    rw [y]


theorem frame (s : Single T) (l : Lively T) (u : T.move 0≠T.move 1)
    (a : First T x m) (b : First T y n) (am : 4≤m) (bn : 4≤n)
    (e : x.2.length=y.2.length) (r : ends T x=ends T y) : x=y := by
  obtain ⟨d,f,v,t,ne,g⟩ := canonical s l u
  have k : Unique (tiny d f v t 0 0) := fun p q => options d f v t _ _ ne
  have g0 := fit g (witness a (m:=2) am)
  have g1 := fit g (witness b (m:=2) bn)
  have p := congrArg Prod.fst r
  have q := congrArg Prod.snd r
  change x.1=y.1 at p
  change (Triad.step T x).1=(Triad.step T y).1 at q
  rw [p,q,History] at g0
  rw [History] at g1
  have f0 : 1≤(History T (Triad.step T x) 1).length := by
    cases m with
    | zero => omega
    | succ m => rw [First] at a;exact a.2.enough (by omega)
  have f1 : 1≤(History T (Triad.step T y) 1).length := by
    cases n with
    | zero => omega
    | succ n => rw [First] at b;exact b.2.enough (by omega)
  exact Prod.ext p (sameWord k g0 g1 e f0 f1)

theorem opposite (s : Single T) (l : Lively T) (u : T.move 0≠T.move 1)
    (h : First T x n) : n≤12 := by
  let state := fun i => iterateSource (Triad.step T) x i
  have v (y : State) (f : Clear y.2) (e : y.2.length=x.2.length) :
      (Triad.step T y).2.length=x.2.length := (size s f _).trans e
  have r := First.keeps (fun y => y.2.length=x.2.length) v h rfl
  have bound : n-3≤9 := by
    apply numbers (fun i => pairCode (ends T (state i))) _ _ _
    · intro i j a b e
      have p : First T (state i) (n-i) := h.before (by omega)
      have q : First T (state j) (n-j) := h.before (by omega)
      have eq := frame s l u p q (by omega) (by omega)
        ((r i (by omega)).trans (r j (by omega)).symm) (distinct _ _ e)
      rw [eq] at p
      have := p.unique q
      omega
    intro i a
    change pairCode (ends T (state i))<9
    unfold pairCode;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Trim
