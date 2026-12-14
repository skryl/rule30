import Rule30.CompassTriadFinite

/-!
A uniform bound on the generations to inspect. The first cases
use bounded word length or a fixed ending phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

def fuel (n : Nat) := space (4*n)+32

def Active (a b : P) := a≠2 ∧ b≠2 ∧ a≠b

theorem flip {a b : P} (v : Active a b) : Active b a :=
  ⟨v.2.1,v.1,Ne.symm v.2.2⟩

theorem choose (a b c : P) (v : Active a b) (h : c≠2) : c=a ∨ c=b := by
  unfold Active at *
  decide +revert

variable {T : Table} {a b p : P} {x : State} {w u : Word} {m n : Nat}

theorem plenty (n : Nat) : n+32≤fuel n := by
  have h : n≤3^(4*n+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [show 4*(n+1)+1=4*n+1+4 by omega,Nat.pow_add]
      have y : 0<3^(4*n+1) := Nat.pow_pos (by decide)
      omega
  unfold fuel space
  omega

theorem same (v : Active a b) (c : Clear w) (e : a∉w) :
    ∀ i∈w, i=b := by
  intro i hi
  exact (choose _ _ _ v (by rintro rfl;exact c hi)).resolve_left
    (by rintro rfl;exact e hi)

theorem unit (v : Active a b) (u : (T.rule a).length≤1) (z : (T.rule b).length≤1)
    (c : Clear w) (p : P) : (out T p w).length≤w.length := by
  induction w generalizing p with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [one] at c
    have := ih c.2 (p+T.move i)
    rw [out,List.length_append,area,List.length_cons]
    rcases choose _ _ _ v c.1 with rfl|rfl <;> omega

theorem small (v : Active a b) (u : (T.rule a).length≤1) (z : (T.rule b).length≤1)
    (h : First T x n) : n≤fuel x.2.length := by
  have f (s : State) (g : Clear s.2) (l : s.2.length≤4*x.2.length) :
      (step T s).2.length≤4*x.2.length := Nat.le_trans (unit v u z g _) l
  have g := First.keeps (fun s => s.2.length≤4*x.2.length) f h (by omega)
  exact Nat.le_trans (h.bounded (fun i hi => g i (Nat.le_of_lt hi)))
    (Nat.le_add_right _ _)

theorem fixedEnd (v : Active a b) (z : T.move a=0) (s : T.move b=0)
    (c : Clear w) (p : P) : finish T p w=p := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [one] at c
    rw [finish,ih c.2]
    rcases choose _ _ _ v c.1 with rfl|rfl
    · rw [z,addZero]
    rw [s,addZero]

theorem produced (v : Active a b) (z : T.move a=0) (s : T.move b=0)
    (c : Clear w) (i p : P) :
    i∈out T p w ↔ ∃ j∈w, i∈child T p j := by
  induction w generalizing p with
  | nil => simp [out]
  | cons j w ih =>
    rw [one] at c
    have e : T.move j=0 := (choose _ _ _ v c.1).elim (fun h => h ▸ z) (fun h => h ▸ s)
    rw [out,e,addZero,List.mem_append,ih c.2]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨k,r,g⟩)
      · exact ⟨j,.inl rfl,h⟩
      exact ⟨k,.inr r,g⟩
    rintro ⟨k,rfl|r,h⟩
    · exact .inl h
    exact .inr ⟨k,r,h⟩


set_option synthInstance.maxSize 4096 in
theorem tri (i j l : P) (a : i≠2) (b : j≠2) (c : l≠2) (d : j≠l) (e : i≠l) : i=j := by
  decide +revert

theorem fixed (v : Active a b) (z : T.move a=0) (s : T.move b=0)
    (h : First T x n) : n≤2 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        have ne := h.nonempty
        rw [First] at h
        rcases h with ⟨g,h⟩
        rw [First] at h
        rcases h with ⟨y,h⟩
        have u := h
        rw [First] at u
        have t : (step T x).1=x.1 := fixedEnd v z s g _
        have t' : (step T (step T x)).1=x.1 := (fixedEnd v z s y _).trans t
        let W := x.2 ++ (step T x).2
        have safe : Clear W := joined.mpr ⟨g,y⟩
        have k : ∀ i∈(step T (step T x)).2, i∈W := by
          intro i hi
          obtain ⟨j,hj,hij⟩ := (produced v z s y i (step T x).1).mp hi
          rw [t] at hij
          by_cases r : j∈x.2
          · exact List.mem_append_right _ ((produced v z s g _ _).mpr ⟨j,r,hij⟩)
          by_cases a1 : i∈x.2
          · exact List.mem_append_left _ a1
          obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ ne
          have b1 : i≠2 := by rintro rfl;exact u.1 hi
          have b2 : j≠2 := by rintro rfl;exact y hj
          have b3 : l≠2 := by rintro rfl;exact g hl
          have b4 : j≠l := by rintro rfl;exact r hl
          have b5 : i≠l := by rintro rfl;exact a1 hl
          have eq := tri _ _ _ b1 b2 b3 b4 b5
          exact List.mem_append_right _ (eq.symm ▸ hj)
        let I := fun q : State => q.1=x.1 ∧ ∀ i∈q.2, i∈W
        suffices ∀ q, I q → Clear q.2 ∧ I (step T q) by
          exact False.elim (avoid _ this ⟨t',k⟩ h)
        intro q lq
        have c : Clear q.2 := fun d => safe (lq.2 _ d)
        refine ⟨c,(fixedEnd v z s c _).trans lq.1,?_⟩
        intro i hi
        obtain ⟨j,hj,hij⟩ := (produced v z s c _ _).mp hi
        rw [lq.1] at hij
        rcases List.mem_append.mp (lq.2 j hj) with a1|a1
        · exact List.mem_append_right _ ((produced v z s g _ _).mpr ⟨j,a1,hij⟩)
        apply k
        apply (produced v z s y _ _).mpr
        rw [t]
        exact ⟨j,a1,hij⟩

end Rule30.Rotor.Front.Pair.Compass.Triad
