import Rule30.CompassTrimBlocks

/-!
A moving singleton production contracts the word. Three
consecutive productive tokens cannot have a silent output.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
variable {T : Table} {a b p r : P} {x : State} {w : Word} {m n : Nat}

theorem linear (v : Active a b) (e : T.rule a=[]) (g : T.rule b=[r])
    (c : Clear w) (p : P) :
    (out T p w).length+w.count a=w.length := by
  induction w generalizing p with
  | nil => simp [out]
  | cons i w ih =>
    rw [one] at c
    have h := ih c.2 (p+T.move i)
    rw [out,List.length_append,area,List.length_cons]
    rcases choose _ _ _ v c.1 with u|u
    · subst i
      rw [e,List.count_cons_self,List.length_nil]
      omega
    subst i
    rw [g,List.count_cons_of_ne (Ne.symm v.2.2)]
    simp only [List.length_cons,List.length_nil]
    omega

theorem reduction (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r]) (c : Clear w) (h : Clear (out T p w)) :
    3*(out T p w).length≤2*w.length+2 := by
  generalize h0 : w.length=k
  induction k using Nat.strongRecOn generalizing w p with
  | ind k hyp =>
    subst k
    have ih (u : Word) (lt : u.length<w.length) {q : P} (k : Clear u)
        (m : Clear (out T q u)) : 3*(out T q u).length≤2*u.length+2 :=
      hyp _ lt k m rfl
    rcases w with _|⟨i,w⟩
    · simp [out]
    rw [one] at c
    rw [out] at h ⊢
    rcases choose _ _ _ v c.1 with u|u
    · subst i
      rw [(no ..).mpr e,List.nil_append] at h ⊢
      have f := ih w (by simp) c.2 h
      rw [List.length_cons];omega
    subst i
    rcases w with _|⟨j,w⟩
    · simp [out,child,g]
    rw [one] at c
    rw [out,joined] at h
    rw [out,List.length_append,area,g]
    rcases choose _ _ _ v c.2.1 with u|u
    · subst j
      rw [(no ..).mpr e,List.nil_append] at h ⊢
      have f := ih w (by simp;omega) c.2.2 h.2
      simp only [List.length_cons,List.length_nil];omega
    subst j
    rcases w with _|⟨k,w⟩
    · simp [out,child,g]
    rw [one] at c
    rcases choose _ _ _ v c.2.2.1 with u|u
    · subst k
      rw [out,(no ..).mpr e,List.nil_append] at h ⊢
      have f := ih w (by simp;omega) c.2.2.2 (joined.mp h.2).2
      simp only [List.length_append,area,g,List.length_cons,List.length_nil];omega
    subst k
    apply False.elim
    apply triple d (by simp [g]) p w
    rw [out,out,joined];exact h


theorem mustDelete (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r]) (h : First T x (n+3)) :
    a∈x.2 ∨ a∈(Triad.step T x).2 := by
  apply Classical.byContradiction
  intro u
  rcases x with ⟨p,w⟩
  have ne := h.nonempty
  rw [First] at h
  have y := h.2
  rw [First] at y
  have j := y.2
  rw [First] at j
  have prev := same v h.1 (fun f => u (.inl f))
  have now := same v y.1 (fun f => u (.inr f))
  have after : b∈(Triad.step T (Triad.step T (p,w))).2 := by
    apply Classical.byContradiction
    intro z
    exact j.2.nonempty (vanish e (same (flip v) j.1 z) _)
  change w≠[] at ne
  change ∀ i∈w, i=b at prev
  change ∀ i∈out T p w, i=b at now
  obtain ⟨i,w,rfl⟩ := List.exists_cons_of_ne_nil ne
  have first := prev i List.mem_cons_self
  subst i
  have f : p+r=b := now _ (by simp [out,child,g])
  have avoid : p+T.move b+r≠b := by
    intro e
    exact different _ _ d (cancel r _ _ (f.trans e.symm))
  cases w with
  | nil =>
    change b∈out T (finish T p [b]) (out T p [b]) at after
    simp only [out,finish,child,g,List.map_cons,List.map_nil,List.append_nil,f,
      List.mem_singleton] at after
    exact avoid after.symm
  | cons i w =>
    have z : i=b := prev i (by simp)
    subst i
    exact avoid (now _ (by simp [out,child,g]))

theorem drop (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r]) (h : First T x (n+3)) :
    (Triad.step T (Triad.step T x)).2.length<x.2.length := by
  have u := mustDelete v e d g h
  rw [First] at h
  have y := h.2
  rw [First] at y
  have f : (Triad.step T x).2.length+x.2.count a=x.2.length :=
    linear v e g h.1 _
  have j : (Triad.step T (Triad.step T x)).2.length+(Triad.step T x).2.count a=
      (Triad.step T x).2.length := linear v e g y.1 _
  rw [←List.count_pos_iff,←List.count_pos_iff] at u
  omega

theorem weighted (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r]) (h : First T x n) : n≤2*x.2.length := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases z : n≤2
    · have k := List.length_pos_iff.mpr h.nonempty
      omega
    obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
    have k := drop v e d g h
    rw [First] at h
    have w := h.2
    rw [First] at w
    have := ih _ (by omega : j+1<j+3) w.2
    omega


theorem spare (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r]) (h : First T x n) (k : 2*m+5≤n) :
    2^m+2≤x.2.length := by
  induction m generalizing x n with
  | zero =>
    have := weighted v e d g h
    omega
  | succ m ih =>
    obtain ⟨i,rfl⟩ : ∃ i, n=i+3 := ⟨n-3,by omega⟩
    rw [First] at h
    have y := h.2
    rw [First] at y
    have z := y.2
    rw [First] at z
    have f : 3*(Triad.step T x).2.length≤2*x.2.length+2 :=
      reduction v e d g h.1 y.1
    have f' : 3*(Triad.step T (Triad.step T x)).2.length≤2*(Triad.step T x).2.length+2 :=
      reduction v e d g y.1 z.1
    have j := ih y.2 (by omega)
    rw [Nat.pow_succ]
    omega

theorem single (v : Active a b) (e : T.rule a=[]) (d : T.move b≠0)
    (g : T.rule b=[r]) (h : First T x n) : n≤2*x.2.length.log2+6 := by
  by_cases k : 2*(x.2.length.log2+1)+5≤n
  · have u := spare v e d g h k
    have j := (Nat.log2_lt (Nat.ne_of_gt (List.length_pos_iff.mpr h.nonempty))).mp
      (Nat.lt_succ_self x.2.length.log2)
    omega
  omega

theorem deleting (v : Active a b) (e : T.rule a=[]) (h : First T x n) :
    n≤2*x.2.length.log2+6 := by
  by_cases c : Mixed (T.rule b)
  · have := repeated v e c h
    omega
  obtain ⟨m,r,g⟩ := plain c
  by_cases z : T.move b=0
  · have := stationary v e z g h
    omega
  by_cases k : n<3
  · omega
  obtain ⟨i,rfl⟩ : ∃ i, n=i+3 := ⟨n-3,by omega⟩
  have sm := atMost v e z g h
  have eq : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases eq with rfl|rfl|rfl
  · rw [First] at h
    have y := productSize v e h.1 x.1
    have f : (out T x.1 x.2).length=0 := by rw [y,g];simp
    exact False.elim (h.2.nonempty (List.length_eq_zero_iff.mp f))
  · exact single v e z g h
  have := paired v e z g h
  omega

end Rule30.Rotor.Front.Pair.Compass.Trim
