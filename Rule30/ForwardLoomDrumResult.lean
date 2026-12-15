import Rule30.ForwardLoomDrumLink

/-!
The mark is present on the actual first empty step. Thirty-two
ticks later the period-1,401 oscillator at site zero misses a low.
An unrelated pulse cannot mimic the 9-tick word before that time.
-/
namespace Rule30.ForwardLoom.Drum.Source

theorem mark_time (a b : Bool) (w : Tape) (i : Nat)
    (live : ∀ j, j<i → ¬CTS.halted (state a b w j)) :
    note.fires (run (code.row (tape a b w)) (stamp a b w i)) ↔
      CTS.halted (state a b w i) := by
  by_cases h : a=b
  · subst a
    exact iff_of_false ((installed b b w).off.2.1 _) (infinite b w i)
  have e : a=(!b) := by cases a <;> cases b <;> simp_all
  subst a
  have u : i≤index (!b) b w := Nat.le_of_not_gt fun l => live _ l (terminal b w)
  rcases Nat.lt_or_eq_of_le u with l|l
  · have g := earlier (!b) b w l
    rw [last_stamp] at g
    exact iff_of_false ((installed (!b) b w).first.2 _ g) (continuing b w l)
  subst i
  rw [last_stamp]
  exact iff_of_true (installed (!b) b w).first.1 (terminal b w)

theorem quiet (a b : Bool) (w : Tape) (i : Nat)
    (live : ∀ j, j<i → ¬CTS.halted (state a b w j)) {t : Nat} (u : t<stamp a b w i) :
    ¬note.fires (run (code.row (tape a b w)) t) := by
  by_cases h : a=b
  · subst a;exact (installed b b w).off.2.1 t
  have e : a=(!b) := by cases a <;> cases b <;> simp_all
  subst a
  apply (installed (!b) b w).first.2
  have d : i≤index (!b) b w := Nat.le_of_not_gt fun v => live _ v (terminal b w)
  rw [←last_stamp (!b) b w]
  rcases Nat.lt_or_eq_of_le d with f|f
  · exact Nat.lt_trans u (earlier _ _ _ f)
  rw [←f];exact u

inductive Rel : Config → Row → Prop where
  | execute (a b : Bool) (w : Tape) (i : Nat)
      (live : ∀ j, j<i → ¬CTS.halted (state a b w j)) :
    Rel (state a b w i) (run (code.row (tape a b w)) (stamp a b w i))

def simulation : Simulation (@CTS.next program) (@CTS.halted program) note where
  Rel := Rel
  finish := by
    intro s x g h
    cases g with
    | execute a b w i l => exact ⟨0,(mark_time a b w i l).mpr h⟩
  advance := by
    intro s x g h
    cases g with
    | execute a b w i l =>
      have e : ∀ j, j<i+1 → ¬CTS.halted (state a b w j) := by
        intro j v
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with u|u
        · exact l j u
        subst j;exact h
      have r := (rising a b w).2 i
      have s : CTS.next (state a b w i)=state a b w (i+1) := (add _ i 1).symm
      refine ⟨stamp a b w (i+1)-stamp a b w i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt r),s]
        exact Rel.execute a b w (i+1) e
      intro j u
      rw [←run_add]
      exact quiet a b w (i+1) e (by omega)

theorem init (a b : Bool) (w : Tape) :
    simulation.Rel (CTS.initial program (tape a b w)) (code.row (tape a b w)) := by
  have z := Rel.execute a b w 0 (by intro j h;omega)
  rw [(rising a b w).1,run] at z
  exact z

theorem spatial (a b : Bool) (w : Tape) :
    Halts CTS.next CTS.halted (CTS.initial program (tape a b w)) ↔
      note.eventually (code.row (tape a b w)) :=
  simulation.correct (init a b w)

theorem temporal (a b : Bool) (w : Tape) :
    Halts CTS.next CTS.halted (CTS.initial program (tape a b w)) ↔
      ∃ t, song (code.row (tape a b w)) t := by
  rw [halts]
  by_cases h : a=b
  · subst a
    exact iff_of_false (fun g => g rfl) (fun ⟨t,g⟩ => (installed b b w).off.2.2 t g)
  have e : a=(!b) := by cases a <;> cases b <;> simp_all
  subst a
  exact iff_of_true h ⟨_,(installed (!b) b w).firstSong.1⟩

theorem oscillator (a b : Bool) (w : Tape) :
    Halts CTS.next CTS.halted (CTS.initial program (tape a b w)) ↔
      ∃ t, run (code.row (tape a b w)) t 0≠clock t 0 := by
  rw [halts]
  by_cases h : a=b
  · subst a
    exact iff_of_false (fun g => g rfl) (fun ⟨t,g⟩ => g ((installed b b w).off.1 t 0 (by decide)))
  have e : a=(!b) := by cases a <;> cases b <;> simp_all
  subst a
  exact iff_of_true h ⟨cut b w+32,(installed (!b) b w).loss probe0 (by omega)⟩

theorem first_break (b : Bool) (w : Tape) :
    let i := index (!b) b w
    let t := stamp (!b) b w i
    let x := line b w
    CTS.halted (state (!b) b w i) ∧ (∀ j, j<i → ¬CTS.halted (state (!b) b w j)) ∧
    note.fires (run x t) ∧ (∀ r, r<t → ¬note.fires (run x r)) ∧
    (∀ r, r<t+32 → run x r 0=clock r 0) ∧ run x (t+32) 0≠clock (t+32) 0 ∧
    song x (t+24) ∧ (∀ r, r<t+24 → ¬song x r) := by
  have g := installed (!b) b w
  dsimp only
  rw [last_stamp]
  exact ⟨terminal b w,fun _ h => continuing b w h,g.first.1,g.first.2,
    fun _ h => g.clean probe0 (by omega) (by decide),g.loss probe0 (by omega),g.firstSong⟩

end Rule30.ForwardLoom.Drum.Source
