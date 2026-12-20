import Rule30.ComplexityBalanced

/-!
Barrington's width-five computation as a list of independently
selected, time-balanced pulse blocks. A negation toggles a requested
polarity. A binary conjunction uses the four factors of a commutator.
Only conjunction depth contributes to the exponential in the bound.
-/
namespace Rule30.Complexity.Balanced
open Actions
open Actions.Gate
open Pulse.Five (Formula)
open Two.Barrington (Cycle target)
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option Elab.async false
variable {α : Type}

def gate (c : Control α) (q : Cycle) : Script α := (word q).map fun z=>(c,z)
def suffix (q : Cycle) (b : Bool) : Script α := if b then gate .fixed q else []

def compile : Formula α → Cycle → Bool → Script α
  | .zero,q,b => suffix q b
  | .atom x,q,b => gate (.test x b) q
  | .neg f,q,b => compile f q (!b)
  | .both f g,q,b =>
    let u := (target q b).pair.1
    let v := (target q b).pair.2
    compile f u false ++ compile g v false ++
      compile f u.rev false ++ compile g v.rev false ++ suffix q b

theorem append (u v : List Op) (i : Cell) :
    exec (u++v) i=exec v (exec u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons w u ih => exact ih (act w i)

theorem join (a : α → Bool) (u v : Script α) (i : Cell) :
    eval a (u++v) i=eval a v (eval a u i) := by
  rw [eval,List.map_append,append];rfl

theorem choose (a : α → Bool) (c : Control α) (q : Cycle) (i : Cell) :
    eval a (gate c q) (relabel i)=relabel (q.effect (enabled a c) i) := by
  rw [eval,gate,List.map_map]
  cases e : enabled a c with
  | false =>
    cases q <;> simp [Function.comp_def,select,e,Cycle.effect,word,exec,act]
  | true => simpa [Function.comp_def,select,e,Cycle.effect] using cycles q i

theorem finish (a : α → Bool) (q : Cycle) (b x : Bool) (i : Cell) :
    eval a (suffix q b) (relabel ((target q b).effect x i))=
      relabel (q.effect (x ^^ b) i) := by
  cases b
  · rw [Bool.xor_false];rfl
  rw [suffix,if_pos rfl,choose,target,if_pos rfl,Bool.xor_true]
  exact congrArg relabel (Cycle.invert q x i)

theorem simulate (a : α → Bool) (f : Formula α) (q : Cycle) (b : Bool) (i : Cell) :
    eval a (compile f q b) (relabel i)=relabel (q.effect (f.eval a ^^ b) i) := by
  induction f generalizing q b i with
  | zero => exact finish a q b false i
  | atom x => exact choose a (.test x b) q i
  | neg f ih =>
    rw [compile,ih,Formula.eval,show (f.eval a ^^ !b)=((!f.eval a) ^^ b)
      by cases f.eval a <;> cases b <;> rfl]
  | both f g ih jh =>
    simp only [compile,join,ih,jh,Bool.xor_false]
    rw [Cycle.commutator,finish,Formula.eval]

def program (f : Formula α) := compile f .a true

theorem answer (a : α → Bool) (f : Formula α) :
    decide (Actions.run (issue a (program f)) 2=2)=f.eval a := by
  rw [(cost a _ _).2.2]
  change decide (eval a (compile f .a true) (relabel 3)=2)=_
  rw [simulate]
  cases f.eval a <;> rfl

open Two.Barrington (rank)

theorem bound (f : Formula α) (q : Cycle) (b : Bool) :
    3*(compile f q b).length+4≤16*4^rank f := by
  have lim (q : Cycle) (b : Bool) : (suffix (α:=α) q b).length≤4 := by
    cases b
    · simp [suffix]
    simpa [suffix,gate] using short q
  induction f generalizing q b with
  | zero => rw [compile,rank];have h := lim q b;omega
  | atom x => rw [compile,rank,gate,List.length_map];have h := short q;omega
  | neg f ih => exact ih _ _
  | both f g ih jh =>
    let u := (target q b).pair.1
    let v := (target q b).pair.2
    have h := lim q b
    have i := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_left (rank f) (rank g))
    have j := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_right (rank f) (rank g))
    have r := ih u false
    have s := ih u.rev false
    have t := jh v false
    have w := jh v.rev false
    dsimp only [u,v] at r s t w
    simp only [compile,List.length_append,rank,Nat.pow_succ]
    omega

end Rule30.Complexity.Balanced
