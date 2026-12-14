import Rule30.Watched

/-!
One infinite unedited run until a first match, if any. The comparison
uses actual raw cells. The detector is continuously enabled.
-/
namespace Rule30.Watched

def alarm : Detector := ⟨0,[false,true],by decide⟩

theorem alarm_iff (x : Row) : alarm.fires x ↔ x 0=false ∧ x 1=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩⟩
  rintro ⟨a,b⟩ ⟨i,hi⟩
  change i<2 at hi
  match i with
  | 0 => exact a
  | 1 => exact b
  | _+2 => omega

theorem quiet (w j : Nat) (hj : j<4) : ¬ alarm.fires (run (row w) j) := by
  rw [alarm_iff,row]
  match j with
  | 0 => rw [run,edge];simp [Nat.testBit_shiftLeft]
  | 1 =>
    rw [run,run,one _ _ (by simp [Nat.testBit_shiftLeft]),center]
    simp [clock]
  | 2 =>
    rw [run,run,run,one _ _ (by simp [Nat.testBit_shiftLeft]),
      one _ _ (by intro h;omega),center]
    simp [clock]
  | 3 =>
    rw [run,run,run,run,one _ _ (by simp [Nat.testBit_shiftLeft]),
      one _ _ (by intro h;omega),one _ _ (by intro h;omega),center]
    simp [clock]
  | _+4 => omega

theorem compare (w : Nat) : alarm.fires (run (row w) 4) ↔ mark w=true := by
  rw [alarm_iff,output,center,edge,contact]
  simp [clock]

/-- The word is literally the suffix starting at site 2. -/
theorem read (w i : Nat) : row w (2+↑i)=w.testBit i := by
  rw [row,show (2:Int)+↑i=1+↑(i+1:Nat) by omega,right]
  simp [Nat.testBit_shiftLeft]

theorem physical (w : Nat) :
    let x := row w
    run x 4 1 = (!(x 2 || x 3) && (x 4 || x 5)) := by
  dsimp only
  rw [output,edge,contact,mark,← read,← read,← read,← read]
  rfl

def done (w : Nat) := mark w=true

def sim : Simulation next done alarm where
  Rel w x := x=row w
  finish := by
    rintro w x rfl e
    exact ⟨4,(compare _).mpr e⟩
  advance := by
    rintro w x rfl e
    refine ⟨4,by decide,reset w ?_,quiet _⟩
    simpa [done] using e

theorem detects (w : Nat) : alarm.eventually (row w) ↔ Halts next done w :=
  (sim.correct (show sim.Rel w (row w) from rfl)).symm

abbrev word := iterateSource next

theorem succ (w n : Nat) : word w (n+1)=next (word w n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (next w)

def live (w n : Nat) := ∀ i<n, mark (word w i)=false

theorem before {w n : Nat} (h : live w n) {i : Nat} (hi : i≤n) : live w i :=
  fun j hj => h _ (by omega)

/-- Equality of complete configurations after every silent pass. -/
theorem orbit {w n : Nat} (h : live w n) : run (row w) (4*n)=row (word w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,run_add,ih (before h (by omega)),reset _ (h n (by omega)),succ]

theorem watch {w n : Nat} (h : live w n) :
    alarm.fires (run (row w) (4*(n+1))) ↔ mark (word w n)=true := by
  rw [Nat.mul_succ,run_add,orbit h,compare]

theorem prior {w n : Nat} (h : live w n) (j : Nat) (hj : j<4*(n+1)) :
    ¬ alarm.fires (run (row w) j) := by
  have a : live w (j/4) := before h (by omega)
  rw [show j=4*(j/4)+j%4 by omega,run_add,orbit a]
  exact quiet _ _ (by omega)

def first (w t : Nat) := alarm.fires (run (row w) t) ∧
  ∀ j<t, ¬ alarm.fires (run (row w) j)

theorem first_iff (w t : Nat) : first w t ↔
    ∃ n, t=4*(n+1) ∧ live w n ∧ mark (word w n)=true := by
  constructor
  · rintro ⟨fire,early⟩
    have pos : 4≤t := Nat.le_of_not_lt fun k => quiet w t k fire
    let n := (t-4)/4
    have l : live w n := by
      intro i hi
      induction i using Nat.strongRecOn with
      | ind i ih =>
        have a : live w i := fun j hj => ih j hj (by omega)
        cases e : mark (word w i)
        · rfl
        exact False.elim (early _ (by unfold n at hi;omega) ((watch a).mpr e))
    have k : mark (word w n)=true := by
      cases h : mark (word w n)
      · have a : live w (n+1) := by
          intro i hi
          by_cases b : i=n
          · exact b.symm ▸ h
          exact l _ (by omega)
        exact False.elim (prior a t (by unfold n;omega) fire)
      · rfl
    exact ⟨n,Nat.le_antisymm (Nat.le_of_not_lt fun e => early _ e ((watch l).mpr k))
      (Nat.le_of_not_lt fun e => prior l t e fire),l,k⟩
  rintro ⟨n,rfl,h,e⟩
  exact ⟨(watch h).mpr e,prior h⟩

end Rule30.Watched
