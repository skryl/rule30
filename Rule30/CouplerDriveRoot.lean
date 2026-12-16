import Rule30.CouplerDriveLimit

/-! From any graph walk on a strip, take a sufficiently long initial
prefix of a real half-line. The outside choices do not enter its cone. -/
namespace Rule30.Coupler.Wicket.Cell.Drive.Graph

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
set_option Elab.async false

def clock (p : Test) : Net where
  Vertex := Fin 22
  last j := east j.val
  edge j b l := p j.val b ∧ l.val=(j.val+1)%22

def low : Test := fun t b => t=0 → b=false
def repeats (w : Nat) : Test := fun t b => b=w.testBit t

variable {p : Test} {n t : Nat} {u : Half}

theorem live (e : acceptsAll p u) : Infinite (clock p) := by
  intro n
  refine ⟨fun t => (⟨t%22,by omega⟩ : Fin 22),evolve u,?_⟩
  intro t
  refine ⟨⟨e t,by dsimp;omega⟩,?_⟩
  intro j _
  cases j with
  | zero =>
    change localRule (east t) _ _ = localRule (east (t%22)) _ _
    simp [east]
  | succ j => rfl

theorem phase {s : Nat → (clock p).Vertex} {y : Nat → Half}
    (w : Fits (clock p) n s y) :
    ∃l,∀j,(s (l+j)).val=j%22 := by
  have f (j : Nat) : (s j).val=((s 0).val+j)%22 := by
    induction j with
    | zero => simp [Nat.mod_eq_of_lt (s 0).isLt]
    | succ j ih =>
      rw [(w j).1.2,ih]
      omega
  refine ⟨22-(s 0).val,?_⟩
  intro j
  rw [f]
  have := (s 0).isLt
  omega

theorem extract (h : Open (clock p) n) : ∃u,accepts p n u := by
  obtain ⟨s,y,w⟩ := h
  obtain ⟨l,v⟩ := phase w
  have f (t i : Nat) (b : i+t<n) : evolve (y l) t i=y (l+t) i := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [←Nat.add_assoc,(w (l+t)).2 i (by omega)]
      cases i with
      | zero =>
        rw [evolve,update,stepAt,ih 0 (by omega),ih 1 (by omega)]
        change localRule (east t) _ _=localRule (east (s (l+t)).val) _ _
        rw [v];simp [east]
      | succ i =>
        rw [evolve,update,stepAt,ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega)]
  refine ⟨y l,?_⟩
  intro j b
  rw [f j 0 (by omega),←v j]
  exact (w (l+j)).1.1

theorem criterion (p : Test) :
    (∃u,acceptsAll p u) ↔ ∀n,Walk (layer (clock p) n) := by
  constructor
  · rintro ⟨u,d⟩ n
    exact (projection _ _).mp (live d n)
  intro w
  exact compact (fun n => extract ((projection _ _).mpr (w n)))

theorem supplied (u : Half) : supply u ↔ acceptsAll low u := by
  constructor
  · intro h t b
    rw [show t=22*(t/22) by omega];exact h _
  intro h j
  exact h _ (Nat.mul_mod_right _ _)

theorem waiting (a : Int) :
    (∃x,Loaded x a ∧ asleep x a) ↔ ∀n,Walk (layer (clock low) n) := by
  rw [existence,←criterion]
  exact exists_congr (fun u => supplied u)

theorem periodic (w : Nat) :
    (∃u,∀t,evolve u t 0=signal w t) ↔ ∀n,Walk (layer (clock (repeats w)) n) :=
  criterion (repeats w)

end Rule30.Coupler.Wicket.Cell.Drive.Graph
