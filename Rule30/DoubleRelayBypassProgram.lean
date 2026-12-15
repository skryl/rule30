import Rule30.DoubleRelayBypassMode

/-!
Only X and new Y triples enter the common test. When an exact
division returns to Y, the program pays just one Y unit per X
pair and tests Y directly. The single-unit loop continues until
an odd remainder hands control and the quotient back to X.
-/
namespace Rule30.Two.RelayBypass
open RelayRate (rate)
open RelayBits (Stage)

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
  | put2
  | single
  | unitPair
  | supply
  | supply2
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
  | .back g => dec (!g) (.undo g) (if g then .single else .collect false)
  | .undo g => dec (!g) (if g then .put g else .undo3) .sink
  | .undo3 => .decY (.put false) .sink
  | .put g => inc g (if g then .back true else .put2)
  | .put2 => .incX (.back false)
  | .single => .decY .unitPair (.back true)
  | .unitPair => .decY .supply (.check true)
  | .supply => .incX .supply2
  | .supply2 => .incX .single
  | .stop => .halt
  | .sink => .decX .sink .sink

def config (p : PC) (g : Bool) (x y : Nat) : Config PC :=
  if g then ⟨p,y,x⟩ else ⟨p,x,y⟩

def finish (g : Bool) : Config PC := ⟨endPC g,0,0⟩
def branch (w : Nat) (g : Bool) := config .branch g (rate g w) 0

def start (w : Nat) (b g : Bool) : Config PC :=
  if b && g then ⟨.single,0,w⟩ else config (.collect g) g (rate g w) 0

def source (a : Stage) (b g : Bool) : Config PC :=
  match a with
  | .pair x y => ⟨.first g,x,y⟩
  | .collect r u => config (.collect g) g (rate g (u+1)) (r+1)
  | .beginE k => start (2*(k+1)) b g
  | .beginO k => start (2*k+1) b g
  | .scanE r u =>
    if b && g then ⟨.single,2*(u+1),2*(r+1)⟩
    else config (.scan g) g (rate g (2*(r+1))) (rate (!g) (u+1))
  | .scanO r u =>
    if b && g then ⟨.single,2*(u+1),2*r+1⟩
    else config (.scan g) g (rate g (2*r+1)) (rate (!g) (u+1))
  | .second r u =>
    if b && g then ⟨.unitPair,2*u,2*r⟩
    else config (.pair g) g (rate g (2*r)) (rate (!g) u)
  | .restore k =>
    if b && g then ⟨.single,2*(k+1),0⟩
    else config (.scan g) g 0 (rate (!g) (k+1))
  | .back r u => config (.undo g) g (u+1+if g then 0 else u+1) (rate (!g) (r+1)-1)
  | .done => ⟨.check g,0,0⟩

theorem entry_source (w : Nat) (b g : Bool) (h : 0<w) :
    source (Stage.entry w) b g=start w b g := by
  unfold Stage.entry;split <;> rw [source] <;> congr 1 <;> omega

def times (a : Stage) (b g : Bool) : List Nat :=
  match a with
  | .beginE _ => if b && g then [8,524,525] else a.times g
  | .beginO _ => if b && g then [] else a.times g
  | .scanE _ _ => if b && g then [8,524,525] else a.times g
  | .scanO _ _ => if b && g then [] else a.times g
  | .second 0 _ => a.times g
  | .second (_+1) _ => if b && g then [524,525] else a.times g
  | .restore _ => if g then [4,5,524,527] else a.times g
  | .back _ _ => if g then [524,527] else a.times g
  | .pair _ _ | .collect _ _ | .done => a.times g

abbrev ListStep := List (Nat × Config PC)

def labels : Config PC → List Nat → ListStep
  | _,[] => []
  | s,t::ts => let q := Two.step program s; (t,q)::labels q ts

def trace (a : Stage) (b g : Bool) := labels (source a b g) (times a b g)

inductive Chain (a : Stage) (b g : Bool) : Nat → Config PC → ListStep → Prop
  | last (e : a.empty=true) : Chain a b g 8 (finish g) []
  | next {t q} (e : a.empty=false) (time : t≤527) (active : q.pc≠.stop)
      (step : Two.step program q=source a.next (advance a b) (a.pick g)) : Chain a b g t q []
  | move {t q u v xs} (later : t<u) (time : u≤527) (active : q.pc≠.stop)
      (step : Two.step program q=v) (more : Chain a b g u v xs) : Chain a b g t q ((u,v)::xs)

private def Checks (a : Stage) (b g : Bool) : Nat → Config PC → List Nat → Prop
  | t,q,[] => if a.empty then t=8 ∧ q=finish g
    else t≤527 ∧ q.pc≠.stop ∧ Two.step program q=source a.next (advance a b) (a.pick g)
  | t,q,u::us => t<u ∧ u≤527 ∧ q.pc≠.stop ∧ Checks a b g u (Two.step program q) us

private theorem checked {a : Stage} {b g : Bool} {t : Nat} {q : Config PC} {ts : List Nat}
    (h : Checks a b g t q ts) : Chain a b g t q (labels q ts) := by
  induction ts generalizing t q with
  | nil =>
    rw [Checks] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := h;exact .last (by assumption)
    exact .next (by simp_all) h.1 h.2.1 h.2.2
  | cons u us ih =>
    rw [Checks] at h
    exact .move h.1 h.2.1 h.2.2.1 rfl (ih h.2.2.2)

private theorem entry_succ (w : Nat) (b g : Bool) :
    source (Stage.entry (w+1)) b g=start (w+1) b g :=
  entry_source _ _ _ (by omega)

set_option maxHeartbeats 3500000 in
theorem table (a : Stage) (b g : Bool) : Chain a b g 0 (source a b g) (trace a b g) := by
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
  all_goals cases b
  all_goals
    simp only [advance,times,Stage.next,Stage.times,Stage.initial,Stage.more,Stage.credit,Stage.head,
      Stage.payment,Choice.select,Stage.empty,Stage.pick,Stage.turn,Checks,
      List.cons_append,List.nil_append,Bool.xor_false,Bool.xor_true,
      Bool.false_eq_true,if_true,if_false,Bool.not_false,Bool.not_true,
      entry_succ]
    simp [source,start,advance,Stage.next,Stage.times,Stage.initial,Stage.more,Stage.credit,Stage.head,
      Stage.payment,Choice.select,Stage.empty,Stage.pick,Stage.turn,Checks,finish,config,
      Two.step,program,inc,dec,endPC,rate,Nat.mul_succ] <;> (first | omega | simp [RelayRate.value] <;> omega)

end Rule30.Two.RelayBypass
