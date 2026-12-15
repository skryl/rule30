import Rule30.CompassBellApertureSevenSparkBit

/-!
One ordinary launch, with no additional changes. The detector is
enabled on the very first row including the changed cell.
-/
namespace Rule30.Watched.Control.Seven.Edge.Spark
open Harbor (detector)
open Spring (expect swap unedited)

theorem four (x j : Nat) (h : j≤4) :
    run (build (Harbor.rail 11) x) j=build (Harbor.rail (11+j)) (Control.high j x) := by
  have f (i : Nat) (u : i<4) : Harbor.clock (11+i)=true :=
    (show ∀ k : Fin 4, Harbor.clock (11+k.val)=true by decide +kernel) ⟨i,u⟩
  have g (i x : Nat) : Control.high (i+1) x=tick true (Control.high i x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [Control.high];exact ih _
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,ih (by omega),Harbor.move _ _ (by simp [f j (by omega)]),f j (by omega),g,Nat.add_assoc]

theorem ready (y : Nat) : Harbor.Ready (run (flip (wall 3 y) 0) 4) true := by
  rw [edited,four _ _ (by decide),Harbor.period 0]
  refine ⟨_,?_,rfl⟩
  rw [Harbor.accept,(Harbor.moveMatch (n:=12) 4 (initial16 y)).clip]
  decide +kernel

theorem early (y : Nat) {j : Nat} (h : j<4) : ¬detector.fires (run (flip (wall 3 y) 0) j) := by
  rw [edited,four _ _ (by omega),Harbor.when]
  rintro ⟨u,_,_,w⟩
  rw [show j=2 by omega,(Harbor.moveMatch (n:=14) 2 (initial16 y)) 2 (by decide)] at w
  exact Bool.false_ne_true w

theorem phaseTrue (k : Nat) : expect swap true unedited k=true ↔ ∃ n,k=2*n := by
  have a (n : Nat) : expect swap true unedited (n+2)=expect swap true unedited n := by
    rw [expect,expect]
    cases expect swap true unedited n <;> rfl
  have p (n : Nat) : expect swap true unedited (2*n)=true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,a,ih]
  constructor
  · intro u
    by_cases h : k%2=0
    · exact ⟨k/2,by omega⟩
    rw [show k=2*(k/2)+1 by omega,expect,p] at u
    exact False.elim (Bool.false_ne_true u)
  rintro ⟨n,rfl⟩
  exact p _

theorem fires (y u : Nat) :
    detector.fires (run (flip (wall 3 y) 0) u) ↔ ∃ k,u=17+30*k := by
  by_cases h : u<4
  · exact iff_of_false (early y h) (by rintro ⟨k,v⟩;omega)
  have m := ready y
  have v := m.every (u-4)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt h)] at v
  rw [v]
  constructor
  · rintro ⟨k,p,q⟩
    rw [m.output,phaseTrue] at q
    obtain ⟨j,rfl⟩ := q
    exact ⟨j,by unfold Harbor.due at p;omega⟩
  rintro ⟨k,rfl⟩
  exact ⟨2*k,by unfold Harbor.due;omega,by rw [m.output,phaseTrue];exact ⟨k,rfl⟩⟩

theorem switch (n u : Nat) (b : Bool) :
    let s := Spring.replace b (run quietRow (15*n)) 0
    detector.fires (run s u) ↔ b=true ∧ ∃ k,u=17+30*k := by
  cases b
  · refine iff_of_false ?_ (by simp)
    change ¬detector.fires (run (run quietRow (15*n)) u)
    rw [←run_add];exact silent _
  obtain ⟨y,h⟩ := waiting n
  rw [h]
  exact (fires _ _).trans (and_iff_right rfl).symm

end Rule30.Watched.Control.Seven.Edge.Spark
