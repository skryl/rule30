import Rule30.DoubleRelayFrameEdit

/-!
One fixed program with independent natural X and Y. Each positive
DECX alternates INCY and a positive DECY. The odd exit restores Y.
The remembered mode selects the ordinary or complemented first
remainder. The remaining program is the original Fold table.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair

inductive PC where
  | probe (q : Bool)
  | pay (q : Bool)
  | restore
  | first | second | third | fourth | save | add3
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
  | .probe true => .decX (.pay true) .restore
  | .pay false => .incY (.probe true)
  | .pay true => .decY (.probe false) (.probe false)
  | .restore => .decY .first .first
  | .first => .decY .second .add3
  | .second => .decY .third (.base .keep2)
  | .third => .decY .fourth (.base .keep1)
  | .fourth => .decY .save (.base .add)
  | .save => .incX .first
  | .add3 => .decY (.base .add2) (.base .add2)
  | .base l => liftOp (Fold.table l)

def lift (s : Fold.State) : Config := ⟨.base s.pc,s.x,s.y⟩
def item (r : Blocks.Report) : Item := (.base r.1,r.2.1,.base r.2.2)
def finish (q : Bool) := lift (Fold.final q)
def test (q : Bool) (a y : Nat) : Config := ⟨.probe q,a,y+q.toNat⟩
def entry (a y : Nat) := test false a y
def drain (q : Bool) (a y : Nat) : Config := ⟨if q then .first else .base .first,a,y⟩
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

theorem project (s : Fold.State) :
    advance (lift s)=lift (Two.step Fold.table s) ∧
    (done (lift s) ↔ Two.stopped Fold.table s) ∧ report (lift s)=item (Fold.dispatch s) := by
  cases s with
  | mk pc a y =>
    cases h : Fold.table pc <;>
      simp [advance,lift,Two.step,code,h,liftOp,done,Two.stopped,report,item,result,
        Fold.dispatch,Fold.flag] <;> split <;> exact ⟨rfl,rfl⟩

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

theorem baseRun {x y : Fold.State} {r : List Blocks.Report} (h : Blocks.Program x r y) :
    Run (lift x) (r.map item) (lift y) := by
  induction h with
  | done => exact .nil _
  | @step x y r e h ih =>
    rw [List.map_cons,←(project _).2.2]
    exact .more (fun d => e ((project x).2.1.mp d)) (by rw [(project x).1];exact ih)

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
