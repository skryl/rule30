import Rule30.DoubleRelayFramePairContact

/-!
A fixed table that inspects Y, dividing by two on the even
branch and by four on the odd branch. The initial parity loop
on X can pay for one preliminary right shift.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip

inductive PC where
  | probe (q : Bool)
  | preA | preB | preSave
  | first | second | save
  | check (b : Bool) | restore (b : Bool)
  | even | inc | odd | odd2 | gain
  | halt | spin
  deriving Repr, DecidableEq

abbrev Config := Two.Config PC
abbrev Item := PC × Option Bool × PC

def code : PC → Instr PC
  | .probe q => .decX (.probe (!q)) (if q then .preA else .first)
  | .preA => .decY .preB .even
  | .preB => .decY .preSave .even
  | .preSave => .incX .preA
  | .first => .decY .second (.check false)
  | .second => .decY .save (.check true)
  | .save => .incX .first
  | .check b => .decX (.restore b) (if b then .halt else .spin)
  | .restore b => .incX (if b then .odd else .even)
  | .even => .decX .inc .first
  | .inc => .incY .even
  | .odd => .decX .odd2 .first
  | .odd2 => .decX .gain .first
  | .gain => .incY .odd
  | .spin => .decY .spin .spin
  | .halt => .halt

def finish (q : Bool) : Config := ⟨if q then .halt else .spin,0,0⟩
def test (q : Bool) (a y : Nat) : Config := ⟨.probe q,a,y⟩
def entry (a y : Nat) := test false a y
def charge (p : Bool) (a y : Nat) : Config := ⟨if p then .preA else .first,a,y⟩
def pay (b : Bool) (a y : Nat) : Config := ⟨if b then .odd else .even,a,y⟩
def loop (y : Nat) := charge false 0 y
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

theorem one (s z : Config) {rs : List Item} (e : rs=samples 1 s)
    (p : advance s=z) (a : ¬done s) : Run s rs z := by
  rw [e,←p]
  exact .more a (.nil _)

theorem two (s z : Config) {rs : List Item} (e : rs=samples 2 s)
    (p : advance (advance s)=z) (a : ¬done s) (b : ¬done (advance s)) : Run s rs z := by
  rw [e,←p]
  exact .more a (.more b (.nil _))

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

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
