import Rule30.CompassGrowthCounterLineInput

/-!
Two live labels at every phase of a finite cyclic schedule.
An X guard permits every Boolean map of the incoming control on
the nonzero exit. At zero it halts on low. Other phases can lower
a high state according to their Y test. Their low state is retained.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch

inductive Action where
  | testX | testY | putY
  deriving DecidableEq, Repr

structure Cell where
  action : Action
  low : Bool
  high : Bool
  empty : Bool
  deriving DecidableEq, Repr

abbrev Program (k : Nat) := Phase k → Cell
abbrev PC (k : Nat) := Option (Phase k × Bool)
abbrev State (k : Nat) := Two.Config (PC k)

variable {k : Nat} (p : Program k)

def action (q : Phase k) :=
  if q.val=0 then Action.testX else (p q).action

def operations : Ops k := fun q =>
  match action p q with
  | .testX => .decX
  | .testY => .decY
  | .putY => .incY

def route (q : Phase k) (zero b : Bool) :=
  if b then if zero then (p q).empty else (p q).high
  else if action p q=.testX then (!zero && (p q).low) else false

def exit (q : Phase k) (zero b : Bool) :=
  decide (action p q=.testX) && zero && !b

def destination (q : Phase k) (zero b : Bool) : PC k :=
  if exit p q zero b then none else some (next q,route p q zero b)

def instruction (q : Phase k) (b : Bool) : Two.Instr (PC k) :=
  let u := destination p q false b
  let v := destination p q true b
  match action p q with
  | .testX => .decX u v
  | .testY => .decY u v
  | .putY => .incY u

def machine : PC k → Two.Instr (PC k)
  | none => .halt
  | some (q,b) => instruction p q b

variable (m : Money) (b : Bool)

def start (k : Nat) : State k := ⟨some (slot k 0,b),m.x,m.y⟩

def candidate (i : Nat) (u : Bool) : State k :=
  let a := memory (operations p) m i
  ⟨some (slot k i,u),a.x,a.y⟩

def test (i : Nat) := flags (operations p) m i

def transition (i : Nat) := route p (slot k i) (test p m i)

def release (i : Nat) := exit p (slot k i) (test p m i)

def stream : Stream := fun i => driver (transition p m i)

def control : Nat → Bool
  | 0 => b
  | t+1 => transition p m t (control t)

def state (t : Nat) := iterateSource (Two.step (machine p)) (start m b k) t

theorem stopped (c : State k) : Two.stopped (machine p) c ↔ c.pc=none := by
  rw [Two.stopped]
  cases c.pc with
  | none => exact iff_of_true rfl rfl
  | some q =>
    rcases q with ⟨q,d⟩
    rw [machine,instruction]
    cases action p q <;> simp

theorem flag (i : Nat) :
    test p m i=(operations p (slot k i)).flag (memory (operations p) m i) :=
  Pairing.test _ _ _

theorem progress (t : Nat) (u : Bool) :
    Two.step (machine p) (candidate p m t u)=
      let d := candidate p m (t+1) (transition p m t u)
      if release p m t u then {d with pc := none} else d := by
  rw [Two.step,candidate,candidate,update,transition,release,flag]
  simp only [machine,instruction,destination,advance,operations]
  cases a : action p (slot k t) <;> simp only [Op.flag,Op.act,decide_eq_true_eq] <;>
    split <;> simp_all [exit]
  all_goals split <;> rfl

theorem successor (t : Nat) :
    state p m b (t+1)=Two.step (machine p) (state p m b t) := Stop.successor _ _ _

theorem frozen {t : Nat} (h : (state p m b t).pc=none) :
    state p m b (t+1)=state p m b t := by
  rw [successor,Two.step,h,machine]

theorem active (t : Nat) :
    (state p m b t).pc≠none →
      state p m b t=candidate p m t (control p m b t) := by
  induction t with
  | zero => intro _;rfl
  | succ t ih =>
    intro a
    by_cases g : (state p m b t).pc=none
    · rw [frozen p m b g] at a
      contradiction
    rw [successor,ih g,progress] at a ⊢
    dsimp only at a ⊢
    split
    · rename_i e;rw [if_pos e] at a;exact False.elim (a rfl)
    rfl

theorem failure (t : Nat) :
    (state p m b (t+1)).pc=none ↔ (state p m b t).pc=none ∨
      release p m t (control p m b t)=true := by
  by_cases g : (state p m b t).pc=none
  · rw [frozen p m b g]
    exact iff_of_true g (.inl g)
  rw [successor,active p m b t g,progress]
  cases release p m t (control p m b t) <;> simp [candidate]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
