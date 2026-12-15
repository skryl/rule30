import Rule30.DoubleRelayBitsStep

/-!
An ordinary two-counter program. Divide the group count by two,
paying groups into the opposite register. A leftover group leaves
the quotient there. An exact division transfers it back. Empty
tests distinguish a final singleton from the other odd rounds.
-/
namespace Rule30.Two.RelayBits
open RelayRate (rate value)

inductive PC
  | first (g : Bool)
  | second (g z : Bool)
  | pay (g : Bool)
  | pay2 (g : Bool)
  | pay3
  | collect (g : Bool)
  | branch
  | other
  | scan (g : Bool)
  | take (g : Bool)
  | take3
  | pair (g : Bool)
  | debit (g : Bool)
  | debit3
  | add (g : Bool)
  | add2 (g : Bool)
  | add3
  | check (g : Bool)
  | replace (g : Bool)
  | back (g : Bool)
  | undo (g : Bool)
  | undo3
  | put (g : Bool)
  | put2 (g : Bool)
  | put3
  | stop
  | sink
  deriving DecidableEq, Repr

def dec (g : Bool) (nz z : PC) : Instr PC := if g then .decY nz z else .decX nz z
def inc (g : Bool) (p : PC) : Instr PC := if g then .incY p else .incX p
def endPC (g : Bool) : PC := if g then .sink else .stop

def program : PC → Instr PC
  | .first g => dec g (.second g false) (.second g true)
  | .second g z => dec (!g) (if z then .pay g else .first (!g))
      (if z then endPC g else .pay (!g))
  | .pay g => inc g (.pay2 g)
  | .pay2 g => inc g (if g then .pay3 else .collect g)
  | .pay3 => .incY (.collect true)
  | .collect g => dec (!g) (.pay g) .branch
  | .branch => .decX (.take false) .other
  | .other => .decY (.take true) .sink
  | .scan g => dec g (.take g) (.back g)
  | .take g => dec g (if g then .take3 else .pair g) .sink
  | .take3 => .decY (.pair true) .sink
  | .pair g => dec g (.debit g) (.check g)
  | .debit g => dec g (if g then .debit3 else .add g) .sink
  | .debit3 => .decY (.add true) .sink
  | .add g => inc (!g) (.add2 g)
  | .add2 g => inc (!g) (if g then .scan g else .add3)
  | .add3 => .incY (.scan false)
  | .check g => dec (!g) (.replace g) (endPC g)
  | .replace g => inc (!g) (.collect (!g))
  | .back g => dec (!g) (.undo g) (.collect g)
  | .undo g => dec (!g) (if g then .put g else .undo3) .sink
  | .undo3 => .decY (.put false) .sink
  | .put g => inc g (.put2 g)
  | .put2 g => inc g (if g then .put3 else .back g)
  | .put3 => .incY (.back true)
  | .stop => .halt
  | .sink => .decX .sink .sink

def config (p : PC) (g : Bool) (x y : Nat) : Config PC :=
  if g then ⟨p,y,x⟩ else ⟨p,x,y⟩

def finish (g : Bool) : Config PC := ⟨endPC g,0,0⟩
def branch (w : Nat) (g : Bool) := config .branch g (rate g w) 0

namespace Stage

def empty : Stage → Bool
  | .pair 0 0 | .done => true
  | _ => false

theorem empty_iff (a : Stage) : a.empty=true ↔ a.left=0 := by
  rw [active]
  cases a with
  | pair x y => cases x <;> cases y <;> simp [empty]
  | _ => simp [empty]

def source : Stage → Bool → Config PC
  | .pair x y,g => ⟨.first g,x,y⟩
  | .collect r u,g => config (.collect g) g (rate g (u+1)) (r+1)
  | .beginE k,g => config (.collect g) g (rate g (2*(k+1))) 0
  | .beginO k,g => config (.collect g) g (rate g (2*k+1)) 0
  | .scanE r u,g => config (.scan g) g (rate g (2*(r+1))) (rate (!g) (u+1))
  | .scanO r u,g => config (.scan g) g (rate g (2*r+1)) (rate (!g) (u+1))
  | .second r u,g => config (.pair g) g (rate g (2*r)) (rate (!g) u)
  | .restore k,g => config (.scan g) g 0 (rate (!g) (k+1))
  | .back r u,g => config (.undo g) g (rate g (u+1)) (rate (!g) (r+1)-1)
  | .done,g => ⟨.check g,0,0⟩

theorem entry_source (w : Nat) (g : Bool) (h : 0<w) :
    (entry w).source g=config (.collect g) g (rate g w) 0 := by
  unfold entry;split <;> rw [source] <;> congr 2 <;> omega

def payment (g : Bool) : List Nat := if g then [524,525,526] else [524,525]
def credit (g : Bool) : List Nat := payment (!g)
def head (g : Bool) : List Nat := if g then [4,5] else [4]
def initial (g : Bool) : List Nat := if g then [4,5,6,7] else [4,5]
def more (g : Bool) : List Nat := if g then [8,9,10] else [8,9]

/-- Times of the instructions strictly after the launch and before
the next launch. The longest block has ten such instructions. -/
def times : Stage → Bool → List Nat
  | .pair 0 0,_ => [5,8]
  | .pair (_+1) (_+1),_ => [5]
  | .pair x y,g => 5::payment (Choice.select x y g)
  | .collect _ _,g => payment g
  | .beginE _,g => initial g ++ more g ++ credit g
  | .beginO _,g => initial g
  | .scanE _ _,g => head g ++ more g ++ credit g
  | .scanO _ _,g => head g
  | .second 0 0,_ => []
  | .second 0 (_+1),_ => [4,524]
  | .second (_+1) _,g => head g ++ credit g
  | .restore _,g => (if g then [4,5] else [4,5,6]) ++ payment g ++ [527]
  | .back _ _,g => (if g then [] else [4]) ++ payment g ++ [527]
  | .done,_ => [8]

end Stage

abbrev ListStep := List (Nat × Config PC)

def labels : Config PC → List Nat → ListStep
  | _,[] => []
  | s,t::ts => let q := Two.step program s; (t,q)::labels q ts

def trace (a : Stage) (g : Bool) := labels (a.source g) (a.times g)

inductive Chain (a : Stage) (g : Bool) : Nat → Config PC → ListStep → Prop
  | last (e : a.empty=true) : Chain a g 8 (finish g) []
  | next {t q} (e : a.empty=false) (time : t≤527) (active : q.pc≠.stop)
      (step : Two.step program q=a.next.source (a.pick g)) : Chain a g t q []
  | move {t q u v xs} (later : t<u) (time : u≤527) (active : q.pc≠.stop)
      (step : Two.step program q=v) (more : Chain a g u v xs) : Chain a g t q ((u,v)::xs)

private def Checks (a : Stage) (g : Bool) : Nat → Config PC → List Nat → Prop
  | t,q,[] => if a.empty then t=8 ∧ q=finish g
    else t≤527 ∧ q.pc≠.stop ∧ Two.step program q=a.next.source (a.pick g)
  | t,q,u::us => t<u ∧ u≤527 ∧ q.pc≠.stop ∧ Checks a g u (Two.step program q) us

private theorem checked {a : Stage} {g : Bool} {t : Nat} {q : Config PC} {ts : List Nat}
    (h : Checks a g t q ts) : Chain a g t q (labels q ts) := by
  induction ts generalizing t q with
  | nil =>
    rw [Checks] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := h;exact .last (by assumption)
    exact .next (by simp_all) h.1 h.2.1 h.2.2
  | cons u us ih =>
    rw [Checks] at h
    exact .move h.1 h.2.1 h.2.2.1 rfl (ih h.2.2.2)

private theorem entry_succ (w : Nat) (g : Bool) :
    (Stage.entry (w+1)).source g=config (.collect g) g (rate g (w+1)) 0 :=
  Stage.entry_source _ _ (by omega)

set_option maxHeartbeats 1400000 in
theorem table (a : Stage) (g : Bool) : Chain a g 0 (a.source g) (trace a g) := by
  apply checked
  cases a
  case' pair x y =>
    rcases x with _|(_|x) <;> rcases y with _|(_|y) <;> cases g
  case' collect r u => cases r <;> cases g
  case' beginE k => cases k <;> cases g
  case' beginO => cases g
  case' scanE r u => cases r <;> cases g
  case' scanO => cases g
  case' second r u => cases r <;> cases u <;> cases g
  case' restore k => cases k <;> cases g
  case' back r u => cases r <;> cases g
  case' done => cases g
  all_goals
    simp only [Stage.next,Stage.times,Stage.initial,Stage.more,Stage.credit,Stage.head,
      Stage.payment,Choice.select,Stage.empty,Stage.pick,Stage.turn,Checks,
      List.cons_append,List.nil_append,Bool.xor_false,Bool.xor_true,
      Bool.false_eq_true,if_true,if_false,Bool.not_false,Bool.not_true,
      entry_succ]
    simp [Stage.source,Stage.next,Stage.times,Stage.initial,Stage.more,Stage.credit,Stage.head,
      Stage.payment,Choice.select,Stage.empty,Stage.pick,Stage.turn,Checks,finish,config,
      Two.step,program,inc,dec,endPC,rate,Nat.mul_succ] <;> try omega

end Rule30.Two.RelayBits
