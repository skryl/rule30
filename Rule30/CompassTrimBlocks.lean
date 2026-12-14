import Rule30.CompassTrimTax

/-!
After one pass of the productive double rule, group equal
neighbors into pairs. The grouped productive rule becomes mixed,
so the repeated-word cutoff applies after the first pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
variable {T : Table} {a b p r : P} {x : State} {w : Word} {m n : Nat}

def double (w : Word) := w.flatMap (fun i => [i,i])

def doubled (x : State) : State := (x.1,double x.2)

def grouped (T : Table) (b r : P) : Table where
  move i := T.move i+T.move i
  rule i := if i=b then [r,T.move b+r] else []

theorem clear (w : Word) : Clear (double w) ↔ Clear w := by
  simp [Clear,double]

theorem product (v : Active a b) (e : T.rule a=[]) (f : T.rule b=[r,r])
    (c : Clear w) (p : P) : ∃ u, out T p w=double u := by
  induction w generalizing p with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    rw [one] at c
    obtain ⟨u,q⟩ := ih c.2 (p+T.move i)
    rw [out,q]
    rcases choose _ _ _ v c.1 with g|g
    · rw [g,(no ..).mpr e];exact ⟨u,rfl⟩
    exact ⟨(p+r)::u,by simp [double,child,g,f]⟩

theorem output (v : Active a b) (e : T.rule a=[]) (f : T.rule b=[r,r])
    (ni : p≠2) (q : P) :
    child T q p ++ child T (q+T.move p) p =
      double (child (grouped T b r) q p) := by
  rcases choose _ _ _ v ni with rfl|rfl
  · simp [child,double,grouped,e,v.2.2]
  simp [child,double,grouped,f,shift]

theorem passes (v : Active a b) (e : T.rule a=[]) (f : T.rule b=[r,r])
    (c : Clear w) (p : P) :
    Triad.step T (p,double w)=doubled (Triad.step (grouped T b r) (p,w)) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [one] at c
    have z := ih c.2 (p+(T.move i+T.move i))
    have h : double (i::w)=i::i::double w := rfl
    rw [h]
    simp only [Triad.step,doubled,finish,out,shift] at z ⊢
    have y := Prod.mk.inj z
    rw [y.1,y.2,←List.append_assoc,output v e f c.1]
    simp [double,grouped]

theorem transfer (v : Active a b) (e : T.rule a=[]) (f : T.rule b=[r,r])
    (h : First T (doubled x) n) : First (grouped T b r) x n := by
  induction n generalizing x with
  | zero =>
    rw [First] at h ⊢
    simpa [doubled,double] using h
  | succ n ih =>
    rw [First] at h ⊢
    have ne := (clear x.2).mp h.1
    refine ⟨ne,ih ?_⟩
    rw [←show Triad.step T (doubled x)=doubled (Triad.step (grouped T b r) x) from
      passes v e f ne _]
    exact h.2

theorem paired (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (f : T.rule b=[r,r]) (h : First T x n) : n≤4 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [First] at h
    obtain ⟨u,g⟩ := product v e f h.1 x.1
    have k : First T (doubled ((Triad.step T x).1,u)) n := by
      simp only [doubled,←g];exact h.2
    have y := transfer v e f k
    have j : (grouped T b r).rule a=[] := by simp [grouped,v.2.2]
    have q : Mixed ((grouped T b r).rule b) := by
      have ne : r≠T.move b+r := by
        intro v
        have z := cancel r 0 (T.move b) ((zeroAdd _).trans v)
        exact d z.symm
      exact ⟨r,by simp [grouped],T.move b+r,by simp [grouped],ne⟩
    have := repeated v j q y
    omega

end Rule30.Rotor.Front.Pair.Compass.Trim
