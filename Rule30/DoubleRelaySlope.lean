import Rule30.DoubleRelayFramePairContact

/-!
A live mode selects two different transfer rates throughout the
remaining program. A complete credit pass from X = n produces
Y = n in low mode and Y = 2n+1 in high mode. Both forms return
to the same family of frames at the next level.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope

inductive PC where
  | probe (q : Bool) | pay (q : Bool) | restoreY
  | alternate | altSecond | altThird | altFourth | altSave | add3
  | first | second | save | scan | once | check | restore | again
  | base (l : Fold.Label)
  deriving Repr, DecidableEq

abbrev Config := Two.Config PC
abbrev Item := PC × Option Bool × PC

def liftOp : Instr Fold.Label → Instr PC
  | .incX u => .incX (.base u)
  | .incY u => .incY (.base u)
  | .decX u v => .decX (.base u) (.base v)
  | .decY u v => .decY (.base u) (.base v)
  | .halt => .halt

def code : PC → Instr PC
  | .probe false => .decX (.pay false) (.base .first)
  | .probe true => .decX (.pay true) .restoreY
  | .pay false => .incY (.probe true)
  | .pay true => .decY (.probe false) (.probe false)
  | .restoreY => .decY .alternate .alternate
  | .alternate => .decY .altSecond .add3
  | .altSecond => .decY .altThird (.base .keep2)
  | .altThird => .decY .altFourth (.base .keep1)
  | .altFourth => .decY .altSave (.base .add)
  | .altSave => .incX .alternate
  | .add3 => .decY (.base .add2) (.base .add2)
  | .first => .decY .second (.base .keep3)
  | .second => .decY .save (.base .add2)
  | .save => .incX .first
  | .scan => .decX .once (.base .judge)
  | .once => .incY .check
  | .check => .decX .restore .again
  | .restore => .incX .scan
  | .again => .decX .first .first
  | .base .keep => .decY .scan .scan
  | .base l => liftOp (Fold.table l)

def finish (q : Bool) : Config := ⟨.base (if q then .halt else .spin),0,0⟩
def test (q : Bool) (a y : Nat) : Config := ⟨.probe q,a,y+q.toNat⟩
def entry (a y : Nat) := test false a y
def drain (q : Bool) (a y : Nat) : Config := ⟨if q then .alternate else .base .first,a,y⟩
def advance (s : Config) := Two.step code s
def done (s : Config) := Two.stopped code s
def result (s : Config) : Option Bool :=
  match code s.pc with
  | .decX _ _ => some (decide (s.x=0))
  | .decY _ _ => some (decide (s.y=0))
  | _ => none
def report (s : Config) : Item := (s.pc,result s,(advance s).pc)

inductive Run : Config → List Item → Config → Prop
  | nil (s : Config) : Run s [] s
  | more {s z rs} (a : ¬done s) (v : Run (advance s) rs z) : Run s (report s::rs) z

def samples : Nat → Config → List Item
  | 0,_ => []
  | n+1,s => report s::samples n (advance s)

variable {s z v : Config} {rs vs : List Item}

theorem Run.join (h : Run s rs z) (g : Run z vs v) : Run s (rs++vs) v := by
  induction h with
  | nil => exact g
  | more a _ ih => exact .more a (ih g)

theorem Run.exact (h : Run s rs z) :
    z=iterateSource advance s rs.length ∧
    ∀ i<rs.length, ¬done (iterateSource advance s i) ∧
      rs[i]?=some (report (iterateSource advance s i)) := by
  induction h with
  | nil => exact ⟨rfl,fun i l => False.elim (Nat.not_lt_zero _ l)⟩
  | @more s z rs e h ih =>
    refine ⟨ih.1,?_⟩
    intro i l
    cases i with
    | zero => exact ⟨e,rfl⟩
    | succ i => exact ih.2 i (by rw [List.length_cons] at l;omega)

theorem Run.split (e : Run s (rs++vs) z) : ∃ t, Run s rs t ∧ Run t vs z := by
  induction rs generalizing s with
  | nil => exact ⟨s,.nil _,e⟩
  | cons c rs ih =>
    rw [List.cons_append] at e
    cases e with
    | more a v =>
      obtain ⟨t,b,g⟩ := ih v
      exact ⟨t,.more a b,g⟩

theorem five (s z : Config) {rs : List Item} (e : rs=samples 5 s)
    (p : advance (advance (advance (advance (advance s))))=z)
    (a : ¬done s) (b : ¬done (advance s)) (c : ¬done (advance (advance s)))
    (d : ¬done (advance (advance (advance s))))
    (f : ¬done (advance (advance (advance (advance s))))) : Run s rs z := by
  rw [e,←p]
  exact .more a (.more b (.more c (.more d (.more f (.nil _)))))

theorem four (s z : Config) {rs : List Item} (e : rs=samples 4 s)
    (p : advance (advance (advance (advance s)))=z)
    (a : ¬done s) (b : ¬done (advance s)) (c : ¬done (advance (advance s)))
    (d : ¬done (advance (advance (advance s)))) : Run s rs z := by
  rw [e,←p]
  exact .more a (.more b (.more c (.more d (.nil _))))

theorem three (s z : Config) {rs : List Item} (e : rs=samples 3 s)
    (p : advance (advance (advance s))=z)
    (a : ¬done s) (b : ¬done (advance s)) (c : ¬done (advance (advance s))) : Run s rs z := by
  rw [e,←p]
  exact .more a (.more b (.more c (.nil _)))

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
