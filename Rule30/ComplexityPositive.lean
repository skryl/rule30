import Rule30.ComplexityCircuit
import Rule30.BobbinLogicTailPrimeFingerBoard

/-!
A direct unsigned input compiler. A command is 0, 1 or a copy of an input.
Negation is done by changing the surrounding constant commands.
-/
namespace Rule30.Complexity.Positive
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Control enabled relabel)
open Actions (Cell)
open Pulse.Five (Formula)
open Two.Barrington (Cycle target rank)
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type}

inductive Pin (α : Type) where
  | z | o | x (key : α)
  deriving Repr, DecidableEq

open Pin

def load (a : α → Bool) : Pin α → Bool
  | z => false
  | o => true
  | x k => a k

abbrev Plan (α : Type) := List (Pin α)

def pattern : Cycle → Control α → Plan α
  | .a,.test k false => [x k,x k,z,x k,x k]
  | .a,.test k true => [z,z,o,x k,o,z,o,x k,z,x k,x k,o]
  | .a,.fixed => [o,o,z,o,o]
  | .ai,.test k false => [z,x k,z,z,x k,x k,z,z,x k,z]
  | .ai,.test k true => [z,x k,o,x k,z,o,x k,x k]
  | .ai,.fixed => [o,z,o]
  | .b,.test k false => [z,z,x k,z,x k,z,x k,z,x k,z]
  | .b,.test k true => [z,x k,x k,o,z,o,x k,x k]
  | .b,.fixed => [z,o,o,z,o,o]
  | .bi,.test k false => [z,z,z,x k,z,z,x k,x k,z,x k]
  | .bi,.test k true => [z,z,o,x k,z,z,x k,x k,z,z,o,x k]
  | .bi,.fixed => [o,z,z,o,o,o]
  | .c,.test k false => [z,z,z,x k,z,x k,z,x k,z,x k]
  | .c,.test k true => [x k,z,x k,x k,o,z,o,x k]
  | .c,.fixed => [o,o,o,z,z,o,z]
  | .ci,.test k false => [z,z,z,z,x k,x k,z,x k,x k,z]
  | .ci,.test k true => [z,z,x k,o,z,z,o,x k,z,z,x k,x k]
  | .ci,.fixed => [z,z,z,o,z,z,o]

def execute (a : α → Bool) (p : Plan α) (i : Cell) := Finger.result (p.map (load a)) i

theorem pair (q : Cycle) (c : Control α) (a : α → Bool) (i : Cell) :
    execute a (pattern q c) (relabel i)=relabel (q.effect (enabled a c) i) := by
  cases c with
  | fixed =>
    cases q <;> simp only [execute,pattern,List.map_cons,List.map_nil,load,enabled] <;>
      decide +revert +kernel
  | test k b =>
    cases q <;> cases b <;> simp only [execute,pattern,List.map_cons,List.map_nil,load,enabled] <;>
      cases a k <;> decide +revert +kernel

theorem short (q : Cycle) (c : Control α) : (pattern q c).length≤12 := by
  cases c with
  | fixed => cases q <;> simp [pattern]
  | test k b => cases q <;> cases b <;> simp [pattern]

theorem constant (q : Cycle) : (pattern (α:=α) q .fixed).length≤7 := by
  cases q <;> simp [pattern]

def suffix (q : Cycle) (n : Bool) : Plan α :=
  if n then pattern q .fixed else []

def compile : Formula α → Cycle → Bool → Plan α
  | .zero,q,b => suffix q b
  | .atom k,q,b => pattern q (.test k b)
  | .neg f,q,b => compile f q (!b)
  | .both f g,q,b =>
    let u := (target q b).pair.1
    let v := (target q b).pair.2
    compile f u false ++ compile g v false ++
      compile f u.rev false ++ compile g v.rev false ++ suffix q b

theorem join (a : α → Bool) (u v : Plan α) (i : Cell) :
    execute a (u++v) i=execute a v (execute a u i) := by
  rw [execute,List.map_append,Finger.result_append];rfl

theorem finish (a : α → Bool) (q : Cycle) (b v : Bool) (i : Cell) :
    execute a (suffix q b) (relabel ((target q b).effect v i))=
      relabel (q.effect (v ^^ b) i) := by
  cases b
  · rw [Bool.xor_false];rfl
  rw [suffix,if_pos rfl,pair,target,if_pos rfl,Bool.xor_true]
  exact congrArg relabel (Cycle.invert q v i)

theorem simulate (a : α → Bool) (f : Formula α) (q : Cycle) (b : Bool) (i : Cell) :
    execute a (compile f q b) (relabel i)=relabel (q.effect (f.eval a ^^ b) i) := by
  induction f generalizing q b i with
  | zero => exact finish a q b false i
  | atom k => exact pair q (.test k b) a i
  | neg f ih =>
    rw [compile,ih,Formula.eval,show (f.eval a ^^ !b)=((!f.eval a) ^^ b)
      by cases f.eval a <;> cases b <;> rfl]
  | both f g ih jh =>
    simp only [compile,join,ih,jh,Bool.xor_false]
    rw [Cycle.commutator,finish,Formula.eval]

def plan (f : Formula α) := compile f .a true

theorem answer (f : Formula α) (a : α → Bool) :
    decide (execute a (plan f) 2=2)=f.eval a := by
  change decide (execute a (compile f .a true) (relabel 3)=2)=_
  rw [simulate]
  cases f.eval a <;> rfl

theorem bound (f : Formula α) (q : Cycle) (b : Bool) :
    3*(compile f q b).length+7≤43*4^rank f := by
  have lim (q : Cycle) (b : Bool) : (suffix (α:=α) q b).length≤7 := by
    cases b
    · simp [suffix]
    exact constant q
  induction f generalizing q b with
  | zero => rw [compile,rank];have h := lim q b;omega
  | atom k => rw [compile,rank];have h := short q (.test k b);omega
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

end Rule30.Complexity.Positive
