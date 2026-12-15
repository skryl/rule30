import Rule30.CompassGrowthCounterRaceCascadeCode

/-!
An ordinary repeated-division program. The lower layout contains
the prefixes of the base-13 numeral, longest first. Every positive
prefix contributes one drain interval and one refill interval, even
if the run will have halted before either is used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division

def hit (r : Fin 13) := haltAt (phase (2+r.val))
def Bad (y : Nat) := ∃ k : Nat,hit (phase (y/13^k))=true

def refill (m y : Nat) := m+13*(y/13+2)
def lastX (m y : Nat) := refill m y+13*(y/13)
def restart (m y : Nat) := lastX m y+13

def probes (m y : Nat) : List Nat :=
  if h : y=0 then [m] else (m+y) :: lastX m y :: probes (restart m y) (y/13)
termination_by y
decreasing_by omega

def plan (y : Nat) := probes 2 y
def alignment (m : Nat) := m%13=2
def openAt (p s m : Nat) := alignment m ∧ s+45≤visit p m

variable {m p s y : Nat}

theorem flag (a : alignment m) (i : Nat) :
    send (phase (m+i))=hit (phase i) := by
  rw [hit,flags]
  congr 1
  apply Fin.ext
  dsimp [phase]
  unfold alignment at a
  omega

theorem cold (a : alignment m) : send (phase m)=false := by
  have f := flag a 0
  exact f.trans (by decide +kernel)

theorem begin_at (p : Nat) : openAt p (meet p) 2 :=
  ⟨by unfold alignment;decide,by unfold visit meet;omega⟩

theorem first_ok (a : openAt p s m) (y : Nat) : s+45≤visit p (m+y) := by
  unfold openAt visit at *;omega

theorem next_ok (a : openAt p s m) (y : Nat) :
    openAt p (finish p (m+y)) (refill m y) := by
  unfold openAt alignment at a ⊢
  unfold finish visit refill
  constructor <;> omega

theorem reset_ok (a : alignment m) (p y : Nat) :
    openAt p (finish p (lastX m y)) (restart m y) := by
  unfold openAt alignment restart finish visit lastX refill
  unfold alignment at a
  constructor <;> omega

theorem refill_cold (a : alignment m) (y : Nat) : send (phase (lastX m y))=false := by
  apply cold
  unfold alignment lastX refill
  unfold alignment at a
  omega

theorem spaced (a : openAt p s m) (y : Nat) : Spaced p s (probes m y) := by
  induction y using Nat.strongRecOn generalizing s m with
  | ind y ih =>
    rw [probes]
    split
    · exact ⟨a.2,True.intro⟩
    exact ⟨first_ok a y,first_ok (next_ok a y) (13*(y/13)),
      ih (y/13) (by omega) (reset_ok a.1 p y)⟩

theorem planned (p y : Nat) : Spaced p (meet p) (plan y) := spaced (begin_at p) y

theorem zero_good : ¬Bad 0 := by
  rintro ⟨k,e⟩
  rw [Nat.zero_div] at e
  exact (by decide +kernel : hit (phase 0)≠true) e

theorem bad (y : Nat) : Bad y ↔ hit (phase y)=true ∨ Bad (y/13) := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => left;simpa using h
    | succ k =>
      right;refine ⟨k,?_⟩
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm,←Nat.pow_succ]
      exact h
  rintro (h|⟨k,h⟩)
  · exact ⟨0,by simpa using h⟩
  exact ⟨k+1,by rwa [Nat.pow_succ,Nat.mul_comm,←Nat.div_div_eq_div_mul]⟩

theorem labels (a : alignment m) (y : Nat) :
    (∃ n∈probes m y,send (phase n)=true) ↔ Bad y := by
  induction y using Nat.strongRecOn generalizing m with
  | ind y ih =>
    rw [probes]
    split
    · rename_i e
      simp [e,cold a,zero_good]
    rename_i e
    rw [bad y,←ih (y/13) (by omega) (reset_ok a 0 y).1,←flag a]
    simp [refill_cold a]

theorem behavior (p x y : Nat) :
    Stop.detector.eventually ((code p plan).row (Growth.input x y)) ↔ x≠p ∨ Bad y := by
  rw [Cascade.behavior _ _ _ _ (planned p y)]
  exact or_congr Iff.rfl (labels (begin_at p).1 y)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
