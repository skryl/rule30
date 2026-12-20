import Rule30.ComplexitySymbolic

/-!
Questions over a family of starts. A play fixes the values of named
input variables, then one ordinary orbit supplies the answer. Neither
quantification nor counting is carried out by the automaton. The
reduction preserves the prefix, the assignment domain and every
winning assignment, including unused variables.
-/
namespace Rule30.Complexity.Symbolic
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Trio
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option Elab.async false
variable {α β : Type}

def satisfiable (q : Instance α) := ∃a, q.predict a=true
def tautology (q : Instance α) := ∀a, q.predict a=true

theorem accepts (f : Logic.Formula α) :
    satisfiable (compile true f) ↔ ∃a,Logic.cnf f a=true := by
  simp only [satisfiable,correct,Logic.eval,if_true]

theorem valid (f : Logic.Formula α) :
    tautology (compile false f) ↔ ∀a,Logic.dnf f a=true := by
  simp [tautology,correct,Logic.eval]

/-- Equality of all leaf answers, including under partial assignments. -/
theorem leaves (outer : Bool) (f : Logic.Formula α) :
    (compile outer f).predict=Logic.eval outer f :=
  funext (correct outer f)

inductive Move (α : Type) where
  | existsBit (key : α)
  | forAllBit (key : α)
  deriving Repr, DecidableEq

variable [DecidableEq α]

def write (a : Assignment α) (k : α) (b : Bool) : Assignment α :=
  fun i => if i=k then b else a i

def play (f : Assignment α → Bool) : List (Move α) → Assignment α → Bool
  | [],a => f a
  | .existsBit k::w,a => play f w (write a k false) || play f w (write a k true)
  | .forAllBit k::w,a => play f w (write a k false) && play f w (write a k true)

def count (f : Assignment α → Bool) : List α → Assignment α → Nat
  | [],a => (f a).toNat
  | k::w,a => count f w (write a k false) + count f w (write a k true)

def game (q : Instance α) (moves : List (Move α)) :=
  play q.predict moves (fun _=>false)

def number (q : Instance α) (keys : List α) :=
  count q.predict keys (fun _=>false)

theorem quantified (outer : Bool) (f : Logic.Formula α) (moves : List (Move α))
    (a : Assignment α) :
    play (compile outer f).predict moves a=play (Logic.eval outer f) moves a := by
  rw [leaves]

theorem qbf (f : Logic.Formula α) (moves : List (Move α)) :
    game (compile true f) moves=play (Logic.cnf f) moves (fun _=>false) := by
  rw [game,quantified]
  rfl

theorem counting (f : Logic.Formula α) (keys : List α) :
    number (compile true f) keys=count (Logic.cnf f) keys (fun _=>false) := by
  rw [number,leaves]
  rfl

theorem mass (f : Assignment α → Bool) (keys : List α) (a : Assignment α) :
    count f keys a + count (fun x=> !(f x)) keys a=2^keys.length := by
  induction keys generalizing a with
  | nil => simp only [count];cases f a <;> rfl
  | cons k w ih =>
    have v := ih (write a k false)
    have u := ih (write a k true)
    rw [count,count,List.length_cons,Nat.pow_succ]
    omega

theorem majority (f : Logic.Formula α) (keys : List α) :
    (2^keys.length<2*number (compile true f) keys) ↔
    count (Logic.cnf f) keys (fun _=>false)>
      count (fun a=> !(Logic.cnf f a)) keys (fun _=>false) := by
  rw [counting]
  have h := mass (Logic.cnf f) keys (fun _=>false)
  omega

end Rule30.Complexity.Symbolic
