import Rule30.LampStopQuintCode
import Rule30.TwoBarrington

/-!
Short actions for the existing Barrington compiler. Conjugating the
six cycles by (0,2,4,1,3) gives words of at most five actions. Each
compiled instruction asks for at most one atom. This is a claim about
the action stream. It need not hold for the packed initial row.
-/
namespace Rule30.LampStop.Quint.Formula
open Pulse.Five (Formula)
open Two.Barrington (Cycle rank target)
open Act
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {α : Type}

def relabel : State → State := pick 0 2 4 1 3

def word : Cycle → List Act
  | .a => [p,q,p]
  | .ai => [p,p,q,p,p]
  | .b => [p,p,p,p,q]
  | .bi => [q,q,p,p]
  | .c => [p,p,q,q]
  | .ci => [q,p,p,p,p]

theorem short (cyc : Cycle) : (word cyc).length≤5 := by cases cyc <;> decide

theorem renamed (cyc : Cycle) (s : State) : eval (word cyc) (relabel s)=relabel (cyc.turn s) := by
  cases cyc <;> decide +revert +kernel

inductive Control (α : Type)
  | always
  | test (x : α) (invert : Bool)

def enabled (v : α → Bool) : Control α → Bool
  | .always => true
  | .test x flip => v x ^^ flip

abbrev Script (α : Type) := List (Control α × Act)

def issue (v : α → Bool) (u : Control α × Act) :=
  if enabled v u.1 then u.2 else .hold

def apply (v : α → Bool) (r : Script α) := eval (r.map (issue v))
def gate (a : Control α) (cyc : Cycle) : Script α := (word cyc).map (fun z => (a,z))
def tail (cyc : Cycle) (n : Bool) : Script α := if n then gate .always cyc else []

def compile : Formula α → Cycle → Bool → Script α
  | .zero,cyc,n => tail cyc n
  | .atom x,cyc,n => gate (.test x n) cyc
  | .neg f,cyc,n => compile f cyc (!n)
  | .both f g,cyc,n =>
    let u := (target cyc n).pair.1
    let w := (target cyc n).pair.2
    compile f u false ++ compile g w false ++ compile f u.rev false ++
      compile g w.rev false ++ tail cyc n

theorem combine (v : α → Bool) (w z : Script α) (s : State) :
    apply v (w++z) s=apply v z (apply v w s) := by rw [apply,List.map_append,append]; rfl

theorem choice (v : α → Bool) (a : Control α) (cyc : Cycle) (s : State) :
    apply v (gate a cyc) (relabel s)=relabel (cyc.effect (enabled v a) s) := by
  rw [apply,gate,List.map_map]
  by_cases h : enabled v a=true
  · simpa [Function.comp_def,issue,h,Cycle.effect] using renamed cyc s
  cases cyc <;> simp [Function.comp_def,issue,h,Cycle.effect,word,eval,Act.apply]

theorem finish (v : α → Bool) (cyc : Cycle) (n b : Bool) (s : State) :
    apply v (tail cyc n) (relabel ((target cyc n).effect b s))=relabel (cyc.effect (b ^^ n) s) := by
  cases n
  · rw [Bool.xor_false];rfl
  rw [tail,if_pos rfl,choice,target,if_pos rfl,Bool.xor_true]
  exact congrArg relabel (Cycle.invert cyc b s)

theorem correct (v : α → Bool) (f : Formula α) (cyc : Cycle) (n : Bool) (s : State) :
    apply v (compile f cyc n) (relabel s)=relabel (cyc.effect (f.eval v ^^ n) s) := by
  induction f generalizing cyc n s with
  | zero => exact finish v cyc n false s
  | atom x => exact choice v (.test x n) cyc s
  | neg f ih =>
    rw [compile,ih,Formula.eval,show (f.eval v ^^ !n)=((!f.eval v) ^^ n)
      by cases f.eval v <;> cases n <;> rfl]
  | both f g ih jh =>
    simp only [compile,combine,ih,jh,Bool.xor_false]
    rw [Cycle.commutator,finish,Formula.eval]

end Rule30.LampStop.Quint.Formula
