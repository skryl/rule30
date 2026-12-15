import Rule30.TwoFiveStation

/-!
A four-label arithmetic loop in ordinary two-counter instructions.
The low bit of a label gives an extra credit when transferring Y
into X. Pairwise division of the resulting X chooses the actual
zero exit. If both the original amount and the extra credit were
odd, one extra Y is removed. This leaves the normalized quotient
while retaining the arithmetic result in the next control label.
-/
namespace Rule30.Two.RelayDigit

abbrev Label := Bool × Bool

structure Table where
  jump : Label → Bool → Label
  accept : Label → Bool

inductive PC
  | openY (q : Label)
  | gift (q : Label)
  | extra (q : Label)
  | back (q : Label)
  | add (q : Label)
  | first (q : Label)
  | second (q : Label)
  | pay (q : Label)
  | trim (q : Label)
  | stop
  | sink
  deriving DecidableEq, Repr

def endPC (p : Table) (q : Label) := if p.accept q then PC.stop else PC.sink

def program (p : Table) : PC → Instr PC
  | .openY q => .decY (.gift q) (endPC p q)
  | .gift q => .incX (if q.2 then .extra q else .back q)
  | .extra q => .incX (.back q)
  | .back q => .decY (.add q) (.first q)
  | .add q => .incX (.back q)
  | .first q => .decX (.second q) (if q.2 then .trim q else .openY (p.jump q false))
  | .second q => .decX (.pay q) (.openY (p.jump q true))
  | .pay q => .incY (.first q)
  | .trim q => .decY (.openY (p.jump q false)) .sink
  | .stop => .halt
  | .sink => .decX .sink .sink

def finish (p : Table) (q : Label) : Config PC := ⟨endPC p q,0,0⟩
def entry (w : Nat) (q : Label) : Config PC := ⟨.openY q,0,w⟩
def loaded (w : Nat) (q : Label) : Config PC := ⟨.first q,w+q.2.toNat,0⟩

def low (w : Nat) := decide (w%2=1)
def exit (b : Bool) (q : Label) := q.2 ^^ b
def advance (p : Table) (b : Bool) (q : Label) := p.jump q (exit b q)

inductive Job
  | load (x y : Nat)
  | pair (n u : Nat)
  deriving DecidableEq, Repr

namespace Job

def done : Job → Bool
  | .load 0 0 => true
  | _ => false

def next : Job → Job
  | .load x 0 => .pair x 0
  | .load x (y+1) => .load (x+1) y
  | .pair (n+2) u => .pair n (u+1)
  | .pair _ u => .load 0 u

def rank : Job → Nat
  | .load x y => 7*x+8*y
  | .pair n u => 5*n+8*u+1

theorem decreases (j : Job) (a : j.done=false) : j.next.rank<j.rank := by
  cases j with
  | load x y => cases y <;> cases x <;> simp [done,next,rank] at a ⊢ <;> omega
  | pair n u => rcases n with _|(_|n) <;> simp [next,rank] <;> omega

def turn : Job → Option Bool
  | .pair 0 _ => some false
  | .pair 1 _ => some true
  | _ => none

def duration (j : Job) := if j.turn.isSome then 390 else 130

def apply (p : Table) (j : Job) (q : Label) := match j.turn with
  | none => q
  | some b => advance p b q

def source : Job → Label → Config PC
  | .load 0 y,q => entry y q
  | .load (x+1) y,q => ⟨.back q,x+1+q.2.toNat,y⟩
  | .pair n u,q => ⟨.first q,n+q.2.toNat,u⟩

def times : Job → Label → List Nat
  | .load 0 0,_ => [1]
  | .load 0 (_+1),q => if q.2 then [1,2] else [1]
  | .load (_+1) 0,_ => []
  | .load (_+1) (_+1),_ => [1]
  | .pair 0 _,q => if q.2 then [130] else []
  | .pair 1 _,q => if q.2 then [1,2,130,131] else [130]
  | .pair (_+2) _,_ => [1,2]

end Job

abbrev Line := List (Nat × Config PC)

def labels (p : Table) : Config PC → List Nat → Line
  | _,[] => []
  | s,t::ts => let q := Two.step (program p) s; (t,q)::labels p q ts

def trace (p : Table) (j : Job) (q : Label) := labels p (j.source q) (j.times q)

inductive Chain (p : Table) (j : Job) (q : Label) : Nat → Config PC → Line → Prop
  | last (e : j.done=true) : Chain p j q 1 (finish p q) []
  | next {t s} (e : j.done=false) (time : t<j.duration) (active : s.pc≠.stop)
      (step : Two.step (program p) s=j.next.source (j.apply p q)) : Chain p j q t s []
  | move {t s u v xs} (later : t<u) (time : u<j.duration) (active : s.pc≠.stop)
      (step : Two.step (program p) s=v) (more : Chain p j q u v xs) :
      Chain p j q t s ((u,v)::xs)

private def Checks (p : Table) (j : Job) (q : Label) : Nat → Config PC → List Nat → Prop
  | t,s,[] => if j.done then t=1 ∧ s=finish p q
    else t<j.duration ∧ s.pc≠.stop ∧ Two.step (program p) s=j.next.source (j.apply p q)
  | t,s,u::us => t<u ∧ u<j.duration ∧ s.pc≠.stop ∧ Checks p j q u (Two.step (program p) s) us

private theorem checked {p : Table} {j : Job} {q : Label} {t : Nat} {s : Config PC} {ts : List Nat}
    (h : Checks p j q t s ts) : Chain p j q t s (labels p s ts) := by
  induction ts generalizing t s with
  | nil =>
    rw [Checks] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := h;exact .last (by assumption)
    exact .next (by simp_all) h.1 h.2.1 h.2.2
  | cons u us ih =>
    rw [Checks] at h
    exact .move h.1 h.2.1 h.2.2.1 rfl (ih h.2.2.2)

theorem table (p : Table) (j : Job) (q : Label) :
    Chain p j q 0 (j.source q) (trace p j q) := by
  apply checked
  rcases q with ⟨g,c⟩
  cases j
  case' load x y => cases y <;> cases x
  case' pair n u => rcases n with _|(_|n)
  all_goals cases c
  all_goals
    simp [Job.times,Job.source,Job.next,Job.apply,Job.duration,Job.turn,Job.done,
      Checks,finish,entry,Two.step,program,advance,exit,Bool.toNat] <;> omega

end Rule30.Two.RelayDigit
