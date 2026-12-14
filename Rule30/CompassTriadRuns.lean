import Rule30.CompassTriadSingle

/-!
The deleting color can change phase while the productive color
has zero increment. For a monochrome production, each surviving
run remains monochrome and every deletion reduces the run count.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

def border (a : P) (w : Word) := if w.head?=some a then 0 else 1

def runs : Word → Nat
  | [] => 0
  | a::w => runs w + border a w

variable {T : Table} {a b p r : P} {x : State} {w : Word} {m n : Nat}

theorem solid (a : P) (w : Word) (n : Nat) :
    runs (List.replicate (n+1) a ++ w)=runs (a::w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,runs,ih]
    simp [border,List.replicate_succ]

theorem block (a : P) (w : Word) (n : Nat) :
    runs (List.replicate n a ++ w)≤runs w+1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [solid,runs]
    unfold border;split <;> omega

theorem blockTwice (a : P) (w : Word) (n : Nat) :
    runs (List.replicate n a ++ (List.replicate n a ++ w))=
      runs (List.replicate n a ++ w) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [solid,runs]
    simp [border,List.replicate_succ]

theorem runCount (w : Word) : runs w≤w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    rw [runs,List.length_cons]
    unfold border;split <;> omega

theorem fewer (v : Active a b) (e : T.rule a=[]) (z : T.move b=0)
    (g : T.rule b=List.replicate m r) (c : Clear w) (p : P) :
    runs (out T p w)≤runs w ∧ (a∈w → runs (out T p w)<runs w) := by
  induction w generalizing p with
  | nil => simp [out]
  | cons i w ih =>
    rw [one] at c
    have k := ih c.2 (p+T.move i)
    rw [out,runs]
    rcases choose _ _ _ v c.1 with h|h
    · subst i
      rw [(no ..).mpr e,List.nil_append]
      by_cases h : w.head?=some a
      · have y : a∈w := by obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp h;exact List.mem_cons_self
        have := k.2 y
        exact ⟨by omega,fun _ => by omega⟩
      rw [border,if_neg h]
      exact ⟨by omega,fun _ => by omega⟩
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
    refine ⟨by omega,fun h => ?_⟩
    have m1 := k.2 ((List.mem_cons.mp h).resolve_left v.2.2)
    omega


theorem vanish (e : T.rule a=[]) (h : ∀ i∈w, i=a) (p : P) : out T p w=[] := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    have f := h b List.mem_cons_self
    rw [out,f,(no ..).mpr e,List.nil_append]
    exact ih (fun i t => h i (List.mem_cons_of_mem _ t)) _

theorem needed (v : Active a b) (e : T.rule a=[]) (z : T.move b=0)
    (g : T.rule b=List.replicate m r) (h : First T x (n+2)) : a∈x.2 := by
  by_cases l : a∈x.2
  · exact l
  have k := List.count_pos_iff.mp (visible v z h)
  simp only [History,List.mem_append,List.not_mem_nil,or_false] at k
  have j := k.resolve_left l
  rw [First] at h
  have prod := (self b z (same v h.1 l) x.1).2
  have u (i : P) (hi : i∈(step T x).2) : i=x.1+r := by
    have f := ((prod _).mp hi).2
    rw [child,g,List.map_replicate] at f
    exact (List.mem_replicate.mp f).2
  have y := h.2
  rw [First] at y
  exact False.elim (y.2.nonempty (vanish e (fun i hi => (u i hi).trans (u a j).symm) _))

theorem stationary (v : Active a b) (e : T.rule a=[]) (z : T.move b=0)
    (g : T.rule b=List.replicate m r) (h : First T x n) : n≤runs x.2+1 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      have k := needed v e z g h
      rw [First] at h
      have f : runs (step T x).2<runs x.2 := (fewer v e z g h.1 _).2 k
      have := ih h.2
      omega

end Rule30.Rotor.Front.Pair.Compass.Triad
