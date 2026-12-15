import Rule30.CompassGrowthCounterStored

/-!
Lift a finite table to labels carrying the table itself. Both
possible outcomes of every physical write preserve the program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
open Two (Instr)

variable {k : Nat} (p : Program k)

def convert : Instr (Label k) → Instr (Label (limit k))
  | .incX q => .incX (tag p q)
  | .incY q => .incY (tag p q)
  | .decX n z => .decX (tag p n) (tag p z)
  | .decY n z => .decY (tag p n) (tag p z)
  | .halt => .halt

def program : Program (limit k) :=
  fun a => convert p (p (index k a))

def save (c : State k) : State (limit k) := ⟨tag p c.pc,c.x,c.y⟩

def load (k : Nat) (s : State (limit k)) : State k :=
  ⟨index k s.pc,s.x,s.y⟩

variable (c : State k)

theorem restored : load k (save p c)=c := by
  simp [load,save,current]

theorem fetched : program p (save p c).pc=convert p (p c.pc) := by
  rw [program,save,current]

theorem same_expected : expected (program p) (save p c)=expected p c := by
  unfold expected amount
  rw [fetched]
  cases p c.pc <;> rfl

theorem same_update (b : Bool) :
    update (program p) (save p c) b=save p (update p c b) := by
  rw [update,fetched,update]
  cases p c.pc <;> cases b <;> rfl

theorem same_step : Two.step (program p) (save p c)=save p (Two.step p c) := by
  rw [←actual,same_expected,same_update,actual]

theorem same_stop : Two.stopped (program p) (save p c) ↔ Two.stopped p c := by
  rw [Two.stopped,fetched,Two.stopped]
  cases p c.pc <;> simp [convert]

theorem same_source (n : Nat) :
    source (program p) (save p c) n=save p (source p c n) := by
  unfold source
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [iterateSource,same_step,ih,iterateSource]

theorem same_distinct : distinct (program p) (save p c) ↔ distinct p c := by
  rw [←distinction,←distinction,same_update,same_update]
  constructor
  · intro h e
    exact h (congrArg (save p) e)
  intro h e
  have t := congrArg (load k) e
  rw [restored,restored] at t
  exact h t

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
