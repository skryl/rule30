import Rule30.CompassGrowthCounterRaceReaderDrain

/-!
One fixed local reader for an entire program. It receives the
ordinary CA row one tick at a time, never the input values or any
visit schedule. The growth suffix has a single parked reader state.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Stop (detector)

def observed (p : Nat) (c : State p) :=
  if c.pc=.bonus then c else Two.step (program p) c

theorem instruction {p : Nat} {c : State p} {z : Row} (a : At p c z)
    (h : ¬terminal p c.pc) : Took c.pc z (observed p c) := by
  unfold observed
  cases a with
  | check x y i u v =>
    rw [if_neg (by simp [test])]
    exact compare y u v
  | down a i b =>
    rw [if_neg (by simp [drain];split <;> simp)]
    exact down a b
  | upX a i b e =>
    rw [if_neg (by simp [extra])]
    exact upX a b e
  | reload a u i b =>
    rw [if_neg (by simp [back])]
    exact reload a u b
  | upY a u i b =>
    rw [if_neg (by simp [give])]
    exact upY a u b
  | stop => exact False.elim (h rfl)
  | more e =>
    rw [if_pos (show (bonus p).pc=.bonus from rfl)]
    refine ⟨1,rfl,.more ?_,?_⟩
    · rintro ⟨t,g⟩
      exact e ⟨1+t,by rw [run_add];exact g⟩
    exact fun t _ g => e ⟨t,g⟩

theorem soon {p : Nat} {c : State p} {z : Row} (a : At p c z) (h : terminal p c.pc) :
    Soon z := by
  unfold terminal at h
  cases a with
  | stop x y a => exact a
  | down => simp [drain] at h;split at h <;> contradiction
  | _ => cases h

def reduction (p : Nat) : Reduction 289 (dispatch p) (terminal p) detector where
  Match q z := ∃ c : State p, c.pc=q ∧ At p c z
  terminal := by
    rintro q z ⟨c,rfl,a⟩ h
    obtain ⟨d,_,g⟩ := soon a h
    exact ⟨d,(Stop.fires _).mpr g.1⟩
  advance := by
    rintro q z ⟨c,rfl,a⟩ h
    obtain ⟨d,g,r,t⟩ := instruction a h
    have f := bounded p c.pc (sense z)
    rw [←dispatch,g] at f
    dsimp only at f
    exact ⟨_,_,g,f.1,by omega,⟨_,rfl,r⟩,t⟩

abbrev Clock (p : Nat) := Timer (Label p) 289
def initial (p : Nat) : Clock p := Timer.waiting (.check (idx p 0)) 289
def stepClock (p : Nat) := Timer.tick (bound:=289) (dispatch p)
def sees (p : Nat) (z : Row) := Timer.detects (dispatch p) (terminal p) (initial p) z

theorem stationary {p : Nat} (c : Clock p) {x y : Row} (h : ∀ j,4≤j → j≤13 → x j=y j) :
    stepClock p c x=stepClock p c y := by
  simp only [stepClock,Timer.tick,dispatch,local_input h]

theorem launch (p x y : Nat) : (reduction p).Match (.check (idx p 0))
    (run ((code p plan).row (Growth.input x y)) 289) := by
  rw [encoded _ _ _ _ (planned p y)]
  exact ⟨test p 0 x y,rfl,At.check x y 0 (Nat.zero_le _) (Nat.zero_le _)⟩

theorem correct (p x y : Nat) :
    sees p ((code p plan).row (Growth.input x y)) ↔
      detector.eventually ((code p plan).row (Growth.input x y)) := by
  apply (reduction p).warmup (Nat.le_refl _) (launch p x y)
  intro i l
  rw [encoded _ _ _ _ (planned p y)]
  exact Cascade.safe _ (Nat.zero_le p) (Nat.zero_le x) (by unfold meet base;omega)

theorem source (p x y : Nat) :
    sees p ((code p plan).row (Growth.input x y)) ↔
      Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) :=
  (correct p x y).trans (Division.correct p x y).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
