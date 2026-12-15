import Rule30.CompassGrowthCounterLineInput

/-!
A fixed two-counter table. One arm earns a single Y unit per X,
the other earns three. A matching grouping of Y returns one X
per pair. The last Y test writes the next arm selection.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

inductive Place where
  | first | odd | even
  deriving DecidableEq, Repr

inductive Phase where
  | boot | send | add | more | close | turn
  | drain (u : Place) | remove (pay : Bool) | last (pay : Bool)
  | refund | restore | finish | loop
  deriving DecidableEq, Repr

abbrev PC := Option (Phase × Bool)
abbrev State := Two.Config PC

def go (q : Phase) (b : Bool) : PC := some (q,b)

def config (q : Phase) (b : Bool) (x y : Nat) : State := ⟨go q b,x,y⟩

def endAt (u : Place) (b : Bool) : PC :=
  go (match u with | .first => .finish | .odd => .send | .even => .restore) (!b)

def debit (q : Phase) (b : Bool) := Two.Instr.decY (go q b) (go q b)

def machine : PC → Two.Instr PC
  | none => .halt
  | some (q,b) =>
    match q with
    | .boot => .decY (go .boot (!b)) (go .send b)
    | .send => .decX (go .add b) (go .turn (!b))
    | .add => .incY (go .more b)
    | .more => .incY (go .close b)
    | .close => if b then .incY (go .send b) else debit .send b
    | .turn => .decX (go (.drain .first) (!b)) (go (.drain .first) (!b))
    | .drain u => .decY (go (.remove (decide (u=.odd))) b) (endAt u b)
    | .remove pay => if b then debit (.last pay) b else .incY (go (.last pay) b)
    | .last pay => debit (if pay then .refund else .drain .odd) b
    | .refund => .incX (go (.drain .even) b)
    | .restore => debit .send (!b)
    | .finish => .decY none (if b then none else go .loop true)
    | .loop => debit .loop b

abbrev next := Two.step machine
abbrev stops := Two.stopped machine
abbrev atTime := iterateSource next
abbrev wins := Halts next stops

def label (s : State) := match s.pc with | none => false | some (_,b) => b

def zero (s : State) :=
  match machine s.pc with
  | .decX .. => decide (s.x=0)
  | .decY .. => decide (s.y=0)
  | _ => false

def flag (s : State) :=
  match s.pc with
  | some (.boot,_) => !zero s
  | _ => zero s

def final (b : Bool) (x : Nat) : State :=
  if b then config .loop true x 0 else ⟨none,x,0⟩

theorem stopped (s : State) : stops s ↔ s.pc=none := by
  rw [stops,Two.stopped]
  cases s.pc with
  | none => exact iff_of_true rfl rfl
  | some pair =>
    rcases pair with ⟨q,b⟩
    cases q <;> cases b <;> simp [machine,debit]

theorem final_label (b : Bool) (x : Nat) : label (final b x)=b := by cases b <;> rfl

theorem final_step (b : Bool) (x : Nat) : next (final b x)=final b x := by cases b <;> rfl

theorem final_fixed (b : Bool) (x t : Nat) : atTime (final b x) t=final b x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [atTime,iterateSource,final_step];exact ih

theorem final_stop (b : Bool) (x : Nat) : stops (final b x) ↔ b=false := by
  rw [stopped];cases b <;> simp [final,config,go]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
