import Rule30.ForwardLoomBraidPulse110Period

/-! A moving oscillator with a local phase break. The same enabled
command is inert on three phases and changes the fourth. -/
namespace Rule30.ForwardLoom.Braid.Pulse110

inductive Phase
  | high | low | middle | rise
  deriving DecidableEq

def Phase.data : Phase → Data
  | .high => ⟨true,true,true⟩
  | .low => ⟨false,false,false⟩
  | .middle => ⟨false,true,false⟩
  | .rise => ⟨false,false,true⟩

def Phase.advance (arm : Bool) : Phase → Phase
  | .high => .low
  | .low => if arm then .rise else .middle
  | .middle => .rise
  | .rise => .high

theorem Phase.correct (u : Bool) (s : Phase) :
    step u s.data=(Phase.advance u s).data := by
  cases u <;> cases s <;> decide

def Plan.phase (p : Plan) : Nat → Phase
  | 0 => .high
  | k+1 => Phase.advance (p.arm k) (p.phase k)

theorem Plan.orbit (p : Plan) (k : Nat) :
    p.value Phase.high.data 0 k=(p.phase k).data := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Plan.value,ih,Nat.zero_add,Phase.correct,Plan.phase]

def Plan.board (p : Plan) (e : Row) := p.seed Phase.high.data e
def beat (x : Row) (k : Nat) := run x (18*k) (site k+5)
def drop (x : Row) (k : Nat) := beat x k=false ∧ beat x (k+1)=false
def trigger (p : Plan) (k : Nat) := p.arm k=true ∧ p.phase k=.low

theorem Plan.observed (p : Plan) (e : Row) (k : Nat) :
    read (atTurn (p.board e) k)=(p.phase k).data :=
  (p.observe Phase.high.data e k).trans (p.orbit k)

theorem Plan.signal (p : Plan) (e : Row) (k : Nat) :
    beat (p.board e) k=(p.phase k).data.b :=
  congrArg Data.b (p.observed e k)

theorem changes (u : Bool) (s : Phase) :
    (s.data.b=false ∧ (Phase.advance u s).data.b=false ↔ u=true ∧ s=.low) ∧
    (¬(u=true ∧ s=.low) → (Phase.advance u s).data.b=(!s.data.b)) := by
  cases u <;> cases s <;> decide

theorem Plan.dropIff (p : Plan) (e : Row) (k : Nat) :
    drop (p.board e) k ↔ trigger p k := by
  rw [drop,p.signal,p.signal,Plan.phase]
  exact (changes (p.arm k) (p.phase k)).1

theorem Plan.alternate (p : Plan) (e : Row) (k : Nat) (h : ¬trigger p k) :
    beat (p.board e) (k+1)=(!beat (p.board e) k) := by
  rw [p.signal,p.signal,Plan.phase]
  exact (changes (p.arm k) (p.phase k)).2 h

theorem Plan.quiet (p : Plan) (e : Row) (k : Nat)
    (h : ∀i,i<k → ¬trigger p i) : beat (p.board e) k=decide (k%2=0) := by
  induction k with
  | zero => rw [p.signal];rfl
  | succ k ih =>
    rw [p.alternate e k (h k (by omega)),ih (fun i l => h i (by omega))]
    by_cases g : k%2=0
    · simp [g,show (k+1)%2≠0 by omega]
    simp [g,show (k+1)%2=0 by omega]

theorem Plan.first (p : Plan) (e : Row) (k : Nat) :
    (drop (p.board e) k ∧ ∀i,i<k → ¬drop (p.board e) i) ↔
    (trigger p k ∧ ∀i,i<k → ¬trigger p i) := by
  simp only [Plan.dropIff]

def normal : Plan := ⟨fun _ => false⟩

theorem steady : Periodic normal 0 1 := ⟨by decide,fun _ _ => rfl⟩

theorem normalBeat (e : Row) (k : Nat) : beat (normal.board e) k=decide (k%2=0) :=
  normal.quiet e k (fun _ _ z => Bool.false_ne_true z.1)

theorem cycle (k : Nat) : normal.phase (4*k)=.high := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)=4*k+1+1+1+1 by omega,Plan.phase,Plan.phase,Plan.phase,Plan.phase,ih]
    rfl

end Rule30.ForwardLoom.Braid.Pulse110
