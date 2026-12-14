import Rule30.CompassTriadSource

/-!
A deleting rule and a stationary monochrome production contract
the run count by a factor two, up to a boundary correction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
variable {T : Table} {a b p r : P} {x : State} {w : Word} {m n : Nat}

theorem fare (v : Active a b) (e : T.rule a=[]) (z : T.move b=0)
    (g : T.rule b=List.replicate m r) (c : Clear w) (p : P) :
    2*runs (out T p w)+border b w≤runs w+1 := by
  induction w generalizing p with
  | nil => simp [out,runs,border]
  | cons i w ih =>
    rw [one] at c
    have k := ih c.2 (p+T.move i)
    rw [out,runs]
    rcases choose _ _ _ v c.1 with h|h
    · subst i
      rw [(no ..).mpr e,List.nil_append]
      unfold border at *
      split at k <;> split <;> split <;> first | omega | simp_all [v.2.2]
    subst i
    have eq : child T p b=List.replicate m (p+r) := by simp [child,g]
    have f : runs (child T p b++out T (p+T.move b) w)≤
        runs (out T (p+T.move b) w)+border b w := by
      by_cases h : w.head?=some b
      · rw [border,if_pos h,Nat.add_zero,z,addZero]
        obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp h
        rw [out,z,addZero,eq,blockTwice]
        exact Nat.le_refl _
      rw [border,if_neg h,eq]
      exact block ..
    rw [show border b (b::w)=0 by simp [border]]
    omega

theorem lonely (c : runs w≤1) (h : a∈w) : ∀ i∈w, i=a := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    rcases w with _|⟨j,w⟩
    · simp at h;subst i;simp
    have positive (i : P) (w : Word) : 0<runs (i::w) := by
      induction w generalizing i with
      | nil => simp [runs,border]
      | cons j w ih =>
        have := ih j
        rw [runs];omega
    have y := positive j w
    rw [runs] at c
    have eq : i=j := by
      by_cases q : j=i
      · exact q.symm
      simp [border,q] at c
      omega
    subst i
    have z : a∈j::w := by simpa using h
    have r := ih (by omega) z
    simpa using r

theorem contraction (v : Active a b) (e : T.rule a=[]) (z : T.move b=0)
    (g : T.rule b=List.replicate m r) (h : First T x (n+2)) :
    2^n+1≤runs x.2 := by
  induction n generalizing x with
  | zero =>
    have c := needed v e z g h
    rw [First] at h
    by_cases low : runs x.2≤1
    · exact False.elim (h.2.nonempty (vanish e (lonely low c) _))
    omega
  | succ n ih =>
    rw [First] at h
    have f := ih h.2
    have y : 2*runs (Triad.step T x).2+border b x.2≤runs x.2+1 := fare v e z g h.1 x.1
    rw [Nat.pow_succ]
    omega

theorem stationary (v : Active a b) (e : T.rule a=[]) (z : T.move b=0)
    (g : T.rule b=List.replicate m r) (h : First T x n) : n≤x.2.length.log2+2 := by
  by_cases high : 2≤n
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have := Nat.le_trans (contraction v e z g h) (runCount _)
    have pos := Nat.two_pow_pos k
    have a := (Nat.le_log2 (by omega : x.2.length≠0)).mpr (by omega : 2^k≤x.2.length)
    omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Trim
