import Rule30.QuickStopCadencePlaneRead

/-! The two discarded inputs have empty appendants. They change the decoded head and leave phase, write enable and lifetime unchanged. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Word Cfg before)

variable {a b c d : Bool} {j : Nat}

theorem agree (a b c d : Bool) (l : 4≤j) :
    stateAt [a,b,c,d] j=stateAt (controls b d) j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | succ k ih =>
    rw [←Nat.add_assoc,stateAt,stateAt,advanceState,advanceState]
    exact congrArg CTS.next ih

theorem equivalent (a b c d : Bool) (j : Nat) :
    (CTS.halted (stateAt [a,b,c,d] j) ↔ CTS.halted (stateAt (controls b d) j)) ∧
    Triplet.writing (stateAt [a,b,c,d] j)=Triplet.writing (stateAt (controls b d) j) := by
  by_cases l : 4≤j
  · rw [agree a b c d l]
    exact ⟨Iff.rfl,rfl⟩
  refine ⟨iff_of_false (fourth a b c d _ (by omega))
    (fourth true b true d _ (by omega)),?_⟩
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem live (h : before (start [a,b,c,d]) j) :
    before (start (controls b d)) j :=
  fun i e z => h i e ((equivalent a b c d i).1.mpr z)

theorem inspect (h : before (start [a,b,c,d]) j) :
    (empty (contact a b c d j)=true ↔ CTS.halted (stateAt [a,b,c,d] j)) ∧
    contact a b c d j 3=decide (j%2=1) := by
  have v := (Independent.inspect (load a b c d).extend.extend.extend (live h)).2
  exact ⟨v.1.trans (equivalent a b c d j).1.symm,v.2⟩

theorem headAt (u : before (start [a,b,c,d]) (j+1)) :
    head (contact a b c d j)=(stateAt [a,b,c,d] j).tape.headD false := by
  have h : before (start [a,b,c,d]) j := fun i l => u i (by omega)
  have g := (Independent.progress (load a b c d).extend.extend.extend (live u)).1
  change Cadence.head (contact a b c d j)=_ at g
  rw [Cadence.head,(inspect h).2] at g
  rw [head,(inspect h).2]
  by_cases l : 4≤j
  · obtain ⟨k,m⟩ := Nat.exists_eq_add_of_le l
    have y : b=true ∨ d=true := by
      cases b <;> cases d <;> simp
      exact u 4 (by omega) (by cases a <;> cases c <;> rfl)
    rw [agree a b c d l]
    subst j
    rw [controls,recurring y,(transition _ _).2.1,
      show (4+k)%2=k%2 by omega] at g ⊢
    cases e : decide (k%2=1) <;> simp [e] at g ⊢
    · simp [g]
    exact g
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl
  · change contact a b c d 0 31=true at g
    change (contact a b c d 0 31 && contact a b c d 0 84)=a
    rw [g,Bool.true_and]
    exact (data _ _ _ _).1
  · rw [show (stateAt [a,b,c,d] 1).tape.headD false=
       (stateAt (controls b d) 1).tape.headD false by cases a <;> rfl]
    rw [if_pos (by decide)] at g ⊢
    exact g
  · have y : contact a b c d 2 31=true := by
      rw [show (stateAt (controls b d) 2).tape.headD false=true by cases b <;> rfl] at g
      exact g
    have z : (stateAt [a,b,c,d] 2).tape.headD false=c := by
      cases a <;> cases b <;> rfl
    rw [z]
    change (contact a b c d 2 31 && contact a b c d 2 84)=c
    rw [y,Bool.true_and]
    exact (data _ _ _ _).2
  rw [show (stateAt [a,b,c,d] 3).tape.headD false=
      (stateAt (controls b d) 3).tape.headD false by cases a <;> cases b <;> cases c <;> rfl]
  rw [if_pos (by decide)] at g ⊢
  exact g

theorem progress (u : before (start [a,b,c,d]) (j+1)) :
    head (contact a b c d j)=(stateAt [a,b,c,d] j).tape.headD false ∧
    append (contact a b c d j)=Triplet.writing (stateAt [a,b,c,d] j) ∧
    next (contact a b c d j)=contact a b c d (j+1) := by
  have v := Independent.progress (load a b c d).extend.extend.extend (live u)
  exact ⟨headAt u,v.2.1.trans (equivalent _ _ _ _ j).2.symm,v.2.2.1⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
