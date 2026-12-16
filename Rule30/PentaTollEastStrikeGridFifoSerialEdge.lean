import Rule30.PentaTollEastStrikeGridFifoSerialMasked

/-! The last disagreement between a row and its translate advances
at speed one. This local form needs only a finite interval of
agreement to the east. No periodicity to the west is required. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Edge
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 740

structure Boundary (x : Row) (r d : Int) (n : Nat) : Prop where
  mark : x r≠x (r+d)
  same : ∀j,r<j → j≤r+n → x j=x (j+d)

variable {x : Row} {r s d : Int} {n m t : Nat}

theorem distinct (a b c e : Bool) (h : a≠b) :
    Rule30.localRule a c e≠Rule30.localRule b c e := by
  intro z
  exact h (by simpa [localRule] using z)

theorem Boundary.step (h : Boundary x r d (n+2)) :
    Boundary (Rule30.step x) (r+1) d n := by
  constructor
  · rw [Rule30.step,Rule30.step,show r+1-1=r by omega,show r+1+d-1=r+d by omega,
      h.same (r+1) (by omega) (by omega),h.same (r+1+1) (by omega) (by omega),
      show r+1+d+1=r+1+1+d by omega]
    exact distinct _ _ _ _ h.mark
  intro j l u
  rw [Rule30.step,Rule30.step,h.same (j-1) (by omega) (by omega),
    h.same j (by omega) (by omega),h.same (j+1) (by omega) (by omega),
    show j+d-1=j-1+d by omega,show j+d+1=j+1+d by omega]

theorem Boundary.later (h : Boundary x r d (n+2*t)) :
    Boundary (run x t) (r+t) d n := by
  induction t generalizing n with
  | zero => simpa using h
  | succ t ih =>
    rw [show n+2*(t+1)=n+2+2*t by omega] at h
    rw [run,show r+↑(t+1:Nat)=r+↑t+1 by omega]
    exact (ih h).step

theorem Boundary.thin (h : Boundary x r d n) (l : m≤n) : Boundary x r d m :=
  ⟨h.mark,fun j a b => h.same j a (by omega)⟩

theorem Boundary.moving (h : Boundary x r d n) (l : 2*t≤n) :
    Boundary (run x t) (r+t) d (n-2*t) := by
  apply Boundary.later
  exact h.thin (by omega)

theorem Boundary.unique (h : Boundary x r d n) (g : Boundary x s d m)
    (l : s≤r+n) (u : r≤s+m) : s=r := by
  rcases Int.lt_trichotomy r s with f|f|f
  · exact False.elim (g.mark (h.same _ f l))
  · exact f.symm
  exact False.elim (h.mark (g.same _ f u))

theorem slope (h : Boundary x r d n) (g : Boundary (run x t) s d m)
    (a : 2*t≤n) (b : s+t≤r+n) (c : r+t≤s+m) : s=r+t :=
  (h.moving a).unique g (by omega) c

theorem forced (h : Boundary x r d n) (l : 2*t≤n) :
    run x t (r+t)≠run x t (r+t+d) ∧
    ∀j,r+t<j → j+t≤r+n → run x t j=run x t (j+d) :=
  ⟨(h.moving l).mark,fun j a b => (h.moving l).same _ a (by omega)⟩

theorem lastDiff {u v : Word} (e : u.length=v.length) (a : u≠v) :
    ∃i,i<u.length ∧ u[i]?≠v[i]? ∧ ∀j,i<j → u[j]?=v[j]? := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at e
    | cons c v =>
      by_cases q : u=v
      · subst v
        refine ⟨0,by simp,by simpa using a,?_⟩
        rintro (_|j) l
        · omega
        rfl
      obtain ⟨i,l,h,k⟩ := ih (by simpa using e) q
      refine ⟨i+1,by simpa using l,h,?_⟩
      rintro (_|j) d
      · omega
      exact k j (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Edge
