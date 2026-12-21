import Rule30.ComplexityMixCompiler
import Rule30.ComplexityJoinBoard

/-!
One-pass OR of arbitrary parity programs. Label 2 means pending
and 3 means success. The chosen double transposition fixes 3 and
sends 2 to 1. Three constant merge fields send 1 and 3 to 3,
preserving 2. The level of a Boolean tree is no longer a cost.
-/
namespace Rule30.Complexity.Uniform.Mix.Collect
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive (Pin Plan load)
open Parity (Program)
open SelectMap (Script)
set_option maxHeartbeats 4200000
set_option maxRecDepth 9600
set_option Elab.async false
variable {α β : Type} {n b d k : Nat}


def state (x : Bool) : Fin 5 := if x then 3 else 2
def merge : Script α := [(.low,.z),(.low,.o),(.low,.o)]
def close : Script α := [(.low,.o)]
def cast (p : Plan α) : Script α := p.map (fun a=>(.perm,a))
def issue (p : Program α) : Script α := cast (p.pins 13) ++ merge

theorem apply (v : α → Bool) (l : Plan α) (i : Fin 5) :
    SelectMap.execute v (cast l) i=Positive.execute v l i := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih =>
    simp only [cast,List.map_cons,SelectMap.execute,SelectMap.Kind.step]
    exact ih _

theorem step (v : α → Bool) (p : Program α) (x : Bool) :
    SelectMap.execute v (issue p) (state x)=state (x || p.value v) := by
  rw [issue,SelectMap.append,apply,p.sound]
  cases p.value v <;> cases x <;> rfl

theorem finish (v : α → Bool) (x : Bool) :
    decide (SelectMap.execute v close (state x)=2)=x := by cases x <;> rfl

def roll (f : β → Program α) (l : List β) : Script α := l.flatMap (fun i=>issue (f i))

theorem running (v : α → Bool) (f : β → Program α) (l : List β) (x : Bool) :
    SelectMap.execute v (roll f l) (state x)=state (x || l.any (fun i=>(f i).value v)) := by
  induction l generalizing x with
  | nil => rw [List.any_nil,Bool.or_false];rfl
  | cons i l ih =>
    rw [roll,List.flatMap_cons,SelectMap.append,step,List.any_cons,←Bool.or_assoc]
    exact ih _

def script (f : β → Program α) (l : List β) : Script α := roll f l ++ close

theorem answer (v : α → Bool) (f : β → Program α) (l : List β) :
    decide (SelectMap.execute v (script f l) 2=2)=l.any (fun i=>(f i).value v) := by
  change decide (SelectMap.execute v (script f l) (state false)=2)=_
  rw [script,SelectMap.append,running v f l false,finish,Bool.false_or]

theorem width (u w : Script α) :
    SelectMap.width (u++w)=SelectMap.width u+SelectMap.width w := by
  induction u with
  | nil => simp [SelectMap.width]
  | cons a u ih =>
    cases a
    rw [List.cons_append,SelectMap.width,SelectMap.width,ih,Nat.add_assoc]

theorem charge (u w : Script α) :
    SelectMap.charge (u++w)=SelectMap.charge u+SelectMap.charge w := by
  induction u with
  | nil => simp [SelectMap.charge]
  | cons a u ih =>
    cases a
    rw [List.cons_append,SelectMap.charge,SelectMap.charge,ih,Nat.add_assoc]

theorem fixed (l : Plan α) :
    SelectMap.width (cast l)=9586*l.length ∧ SelectMap.charge (cast l)=565*l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    change 9586+SelectMap.width (cast l)=_ ∧ 565+SelectMap.charge (cast l)=_
    rw [ih.1,ih.2,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    omega

theorem per (p : Program α) :
    SelectMap.width (issue p)=9586*p.length+22050 ∧ SelectMap.charge (issue p)=565*p.length+1299 := by
  rw [issue,width,charge,(fixed _).1,(fixed _).2,p.size]
  exact ⟨rfl,rfl⟩

theorem total (f : β → Program α) (l : List β) (h : ∀i,(f i).length=k) :
    SelectMap.width (roll f l)=(9586*k+22050)*l.length ∧
    SelectMap.charge (roll f l)=(565*k+1299)*l.length := by
  induction l with
  | nil => simp [roll,SelectMap.width,SelectMap.charge]
  | cons i l ih =>
    simp only [roll,List.flatMap_cons,width,charge,(per (f i)).1,(per (f i)).2,
      h,List.length_cons,Nat.mul_succ]
    unfold roll at ih
    omega

def time (k c : Nat) := 5208+(6780*k+15588)*c
def span (k c : Nat) := 7350+(9586*k+22050)*c

theorem cost (f : β → Program α) (l : List β) (h : ∀i,(f i).length=k) :
    SelectMap.ticks (script f l)=time k l.length ∧
    SelectMap.width (script f l)=span k l.length := by
  obtain ⟨a,e⟩ := total f l h
  rw [script,SelectMap.ticks,charge,width,e,a,time,span,
    show SelectMap.charge (close : Script α)=433 by rfl,
    show SelectMap.width (close : Script α)=7350 by rfl,
    show 6780*k+15588=12*(565*k+1299) by omega,Nat.mul_assoc 12 (565*k+1299)]
  omega

end Rule30.Complexity.Uniform.Mix.Collect
