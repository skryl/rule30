import Rule30.CompassTriadBasic

/-!
If only one color changes the ending phase and that color
emits any child, its third use forces a mark. Two consecutive
passes omitting the color stay silent forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

variable {T : Table} {p a b r : P} {x : State} {u w : Word} {n : Nat}

theorem absent (c : Clear (child T p a)) (m : r∈T.rule a) : p+r≠2 := by
  intro e
  exact c (List.mem_map.mpr ⟨r,m,e⟩)

set_option synthInstance.maxSize 4096 in
theorem three (p d r : P) (u : d≠0)
    (a : p+r≠2) (b : p+d+r≠2) (c : p+d+d+r≠2) : False := by
  revert p d r;decide

theorem uses (v : Active a b) (s : T.move b=0)
    (m : r∈T.rule a) (c : Clear w) (h : Clear (out T p w))
    (j : Nat) (hj : j<w.count a) :
    (finish T p (List.replicate j a))+r≠2 := by
  induction w generalizing j p with
  | nil => simp at hj
  | cons i w ih =>
    rw [one] at c
    rw [out,joined] at h
    rcases choose _ _ _ v c.1 with rfl|rfl
    · rw [List.count_cons_self] at hj
      cases j with
      | zero => exact absent h.1 m
      | succ j =>
        rw [List.replicate_succ,finish]
        exact ih c.2 h.2 _ (by omega)
    rw [s,addZero] at h
    rw [List.count_cons_of_ne (Ne.symm v.2.2)] at hj
    exact ih c.2 h.2 _ hj

theorem twice (v : Active a b) (z : T.move a≠0) (s : T.move b=0)
    (m : T.rule a≠[]) (c : Clear w) (h : Clear (out T p w)) : w.count a≤2 := by
  obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ m
  by_cases e : 2<w.count a
  · have f := uses v s m c h
    exact False.elim (three p _ r z (f 0 (by omega)) (f 1 (by omega)) (f 2 e))
  omega

theorem self (a : P) (h : T.move a=0) (m : ∀ i∈w, i=a)
    (p : P) : finish T p w=p ∧
      (∀ i, i∈out T p w ↔ w≠[] ∧ i∈child T p a) := by
  induction w with
  | nil => simp [finish,out]
  | cons b w ih =>
    have eq := m b List.mem_cons_self
    have f := ih (fun i hi => m _ (List.mem_cons_of_mem _ hi))
    rw [eq,finish,out,h,addZero]
    refine ⟨f.1,fun i => ?_⟩
    rw [List.mem_append,f.2]
    exact ⟨fun u => ⟨by simp,u.elim id And.right⟩,fun u => .inl u.2⟩


theorem visible (v : Active a b) (s : T.move b=0)
    (h : First T x (n+2)) : 0<(History T x 2).count a := by
  rw [List.count_pos_iff,History,History,List.mem_append,List.mem_append]
  apply Classical.byContradiction
  intro g
  have ne := h.nonempty
  have alive := h
  rw [First] at h
  have r := h.2
  rw [First] at r
  have l := same v h.1 (fun e => g (.inl e))
  have m := same v r.1 (fun e => g (.inr (.inl e)))
  let I := fun t : State => t.1=x.1 ∧ ∀ i∈t.2, i=b
  apply avoid I _ ⟨rfl,l⟩ alive
  intro t it
  have f := self b s it.2 t.1
  refine ⟨fun e => v.2.1 (it.2 _ e).symm,f.1.trans it.1,?_⟩
  intro i hi
  have a1 := ((f.2 i).mp hi).2
  rw [it.1] at a1
  exact m _ (((self b s l _).2 i).mpr ⟨ne,a1⟩)

theorem moving (v : Active a b) (z : T.move a≠0) (s : T.move b=0)
    (m : T.rule a≠[]) (h : First T x n) : n≤6 := by
  by_cases l : 6<n
  · have f := twice v z s m (h.clear (by omega : 6≤n))
      (p:=x.1) (by
        rw [spread]
        cases n with
        | zero => omega
        | succ n => rw [First] at h;exact h.2.clear (by omega))
    obtain ⟨k,e⟩ : ∃ k, n=k+7 := ⟨n-7,by omega⟩
    subst n
    have f1 := visible v s h
    rw [First] at h
    have t := h.2
    rw [First] at t
    have f2 := visible v s t.2
    have r := t.2
    rw [First] at r
    have y := r.2
    rw [First] at y
    have f3 := visible v s y.2
    simp only [History,List.count_append,List.count_nil] at f f1 f2 f3
    omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Triad
