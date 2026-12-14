import Rule30.CompassTriadRuns

/-!
With one deleting color and a productive moving color b, a
monochrome block of three b's forces a mark in its children. A
pair of b's emits at most one such pair. This bounds all words
before the first marked generation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

variable {T : Table} {a b p q r : P} {x : State} {w : Word} {m n : Nat}

theorem triple (d : T.move b≠0) (e : T.rule b≠[]) (p : P) (w : Word)
    (h : Clear (out T p (b::b::b::w))) : False := by
  obtain ⟨r,g⟩ := List.exists_mem_of_ne_nil _ e
  rw [out,joined,out,joined,out,joined] at h
  exact three p _ _ d (absent h.1 g) (absent h.2.1 g) (absent h.2.2.1 g)

theorem productSize (v : Active a b) (e : T.rule a=[]) (c : Clear w) (p : P) :
    (out T p w).length=(T.rule b).length*w.count b := by
  induction w generalizing p with
  | nil => simp [out]
  | cons i w ih =>
    rw [one] at c
    rw [out,List.length_append,area,ih c.2]
    rcases choose _ _ _ v c.1 with rfl|rfl
    · rw [e,List.count_cons_of_ne v.2.2]
      simp
    rw [List.count_cons_self,Nat.mul_succ,Nat.add_comm]

theorem contains (v : Active a b) (e : T.rule a=[])
    (g : T.rule b=List.replicate m r) (c : Clear w)
    (h : b∈out T p w) : ∃ u z, out T p w=u++List.replicate m b++z := by
  induction w generalizing p with
  | nil => simp [out] at h
  | cons i w ih =>
    rw [one] at c
    rw [out,List.mem_append] at h
    rw [out]
    rcases h with h|h
    · rcases choose _ _ _ v c.1 with rfl|rfl
      · rw [(no ..).mpr e] at h;contradiction
      have y : child T p i=List.replicate m (p+r) := by simp [child,g]
      rw [y] at h ⊢
      rw [←(List.mem_replicate.mp h).2]
      exact ⟨[],_,rfl⟩
    obtain ⟨u,z,g⟩ := ih c.2 h
    exact ⟨child T p i++u,z,by simp only [g,List.append_assoc]⟩

theorem atMost (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=List.replicate m r) (h : First T x (n+3)) : m≤2 := by
  rw [First] at h
  have f := h.2
  rw [First] at f
  have l := f.2.nonempty
  have k : b∈(step T x).2 := by
    apply Classical.byContradiction
    intro o
    exact l (vanish e (same (flip v) f.1 o) _)
  obtain ⟨u,z,y⟩ := contains v e g h.1 k
  have j := f.2
  rw [First] at j
  have safe : Clear (out T (step T x).1 (out T x.1 x.2)) := j.1
  by_cases a1 : 2<m
  · obtain ⟨i,rfl⟩ : ∃ i, m=i+3 := ⟨m-3,by omega⟩
    rw [y,List.append_assoc,outJoin,joined] at safe
    have silent := safe.2
    simp only [List.replicate_succ,List.cons_append] at silent
    exact False.elim (triple d (by simp [g]) _ _ silent)
  omega


theorem two (d : T.move b≠0) (g : T.rule b=[r,r]) (p : P) :
    (out T p [b,b]).count b≤2 := by
  have l : p+r≠p+T.move b+r := fun e => different p _ d (cancel _ _ _ e)
  by_cases z : p+r=b
  · have f : p+T.move b+r≠b := fun e => l (z.trans e.symm)
    simp [out,child,g,z,List.count_cons_of_ne f]
  simp [out,child,g,List.count_cons_of_ne z]
  exact List.count_le_length

theorem groups (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r,r]) (c : Clear w) (h : Clear (out T p w)) (q : P) :
    (out T q (out T p w)).count b≤(out T p w).count b := by
  induction w generalizing p q with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [one] at c
    rw [out,joined] at h
    rw [out,outJoin,List.count_append,List.count_append]
    apply Nat.add_le_add _ (ih c.2 h.2 _)
    rcases choose _ _ _ v c.1 with e1|e1
    · rw [e1,(no ..).mpr e];exact Nat.le_refl _
    subst i
    have y : child T p b=[p+r,p+r] := by simp [child,g]
    rw [y] at h ⊢
    rcases choose _ _ _ v (one.mp h.1).1 with e1|e1
    · rw [e1,out,out,(no ..).mpr e];simp [out,child,e]
    rw [e1]
    simpa using two d g q

theorem paired (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r,r]) (h : First T x n) : n≤fuel x.2.length := by
  let I := fun y : State => y.2.length≤4*x.2.length ∧ y.2.count b≤2*x.2.length ∧
    ∃ s : State, step T s=y ∧ Clear s.2
  have grow (y : State) (h : Clear y.2) :
      (step T y).2.length=2*y.2.count b := by
    change (out T y.1 y.2).length=_
    rw [productSize v e h,g];rfl
  have next (y : State) (h : Clear y.2) (k : I y) : I (step T y) := by
    obtain ⟨_,bound,t,rfl,f⟩ := k
    have f1 : (step T (step T t)).2.count b≤(step T t).2.count b :=
      groups v e d g f h _
    exact ⟨by rw [grow _ h];omega,by omega,_,rfl,h⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [First] at h
    have u := grow _ h.1
    have k := List.count_le_length (a:=b) (l:=x.2)
    have k1 := List.count_le_length (a:=b) (l:=(step T x).2)
    have first : I (step T x) := ⟨by omega,by omega,_,rfl,h.1⟩
    have keeps := First.keeps I next h.2 first
    have := h.2.bounded (fun i hi => (keeps i (Nat.le_of_lt hi)).1)
    unfold fuel
    omega

end Rule30.Rotor.Front.Pair.Compass.Triad
