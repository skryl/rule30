import Rule30.CompassQueueFlareCascadeSource
import Rule30.CompassQueueFlareCascadeCode

/-! A compiler for every finite tape. The first three cells are
independent physical inputs. Every later cell supplies one command,
and the length determines which phases are accepted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
open Pulse (Word)
open CTS (initial next)
open ForwardLoom.Switch (Command build applyTo)
open ForwardLoom.Switch.Cascade (program target value start)
open Prefix (alarm)

def gate (n : Nat) : Command
  | .first => .second
  | .second => if n%3=0 then .second else .first
  | .third => .first

def letter (n j : Nat) (b : Bool) : Command := fun s =>
  if b=true ∧ (j%3≠0 ∨ n%3≠0) then .first else s

def commands (n j : Nat) : Word → List Command
  | [] => []
  | b::w => letter n j b::commands n (j+1) w

def hold (k : Nat) := List.replicate k (id : Command)
def tail (n : Nat) (u : Word) := gate n::id::commands n 3 u
def script (k : Nat → Nat) (n : Nat) (u : Word) := hold (k n)++tail n u
def ops (k : Nat → Nat) (n : Nat) (u : Word) := build (script k n u)
def code (k : Nat → Nat) := ForwardLoom.Switch.Cascade.code (ops k)
def deadline (k : Nat → Nat) (n : Nat) := 21736*(k n+(n-3)+2)+38

theorem neutral (k : Nat) (z : ForwardLoom.Switch.State) : (hold k).foldl applyTo z=z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hold,List.replicate_succ,List.foldl_cons];exact ih

theorem size (n j : Nat) (u : Word) : (commands n j u).length=u.length := by
  induction u generalizing j with
  | nil => rfl
  | cons b w ih => simp [commands,ih]

def Wanted (n j : Nat) (u : Word) :=
  Seen 1 j u ∨ Seen 2 j u ∨ (n%3≠0 ∧ true∈u)

theorem accept (n j : Nat) (u : Word) (z : ForwardLoom.Switch.State) :
    (commands n j u).foldl applyTo z=.first ↔ z=.first ∨ Wanted n j u := by
  induction u generalizing j z with
  | nil => simp [commands,Wanted,Seen]
  | cons b u ih =>
    rw [commands,List.foldl_cons,ih,applyTo,letter,Wanted,Wanted,Seen,Seen,List.mem_cons]
    cases b <;> rcases show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega with h|h|h <;>
      by_cases e : n%3=0 <;> simp [h,e]

variable (k : Nat → Nat)

theorem letters (n : Nat) (u : Word) : (ops k n u).length=4*(k n+u.length+2) := by
  rw [ops,ForwardLoom.Switch.length,script,tail,List.length_append,hold,List.length_replicate,
    List.length_cons,List.length_cons,size]
  omega

theorem enough (n : Nat) (u : Word) : ForwardLoom.Switch.Cascade.Enough (ops k n u) := by
  rw [ForwardLoom.Switch.Cascade.Enough,letters];omega

theorem compiled (w : Word) :
    (ops k w.length (w.drop 3)).foldl ForwardLoom.Switch.act (ForwardLoom.Switch.Cascade.start w)=.first ↔ Test 0 w := by
  rw [ops,ForwardLoom.Switch.effect,script,List.foldl_append,neutral,tail,
    List.foldl_cons,List.foldl_cons,accept,applyTo,applyTo]
  match w with
  | [] => simp [gate,ForwardLoom.Switch.Cascade.start,value,Test,Wanted,Seen,End]
  | [a] => cases a <;> simp [gate,ForwardLoom.Switch.Cascade.start,value,Test,Wanted,Seen,End]
  | [a,b] => cases a <;> cases b <;> simp [gate,ForwardLoom.Switch.Cascade.start,value,Test,Wanted,Seen,End]
  | a::b::c::u =>
    cases a <;> cases b <;> cases c <;> by_cases h : (u.length+1+1+1)%3=0 <;>
      simp [gate,ForwardLoom.Switch.Cascade.start,value,Test,Wanted,Seen,End,h]

variable (w : Word)

theorem detector :
    Halts next target.marked (initial program w) ↔ alarm.eventually ((code k).row w) := by
  rw [code,ForwardLoom.Switch.Cascade.detected _ _ (enough ..),compiled]
  exact language 0 w

theorem positive (h : Halts next target.marked (initial program w)) :
    Flare.first ((code k).row w) (deadline k w.length) := by
  have g := (ForwardLoom.Switch.Cascade.report _ (w[0]?.getD false)
    (w[1]?.getD false) (w[2]?.getD false) (enough k w.length (w.drop 3))).1
    ((compiled k w).mpr ((language 0 w).mp h))
  rw [letters,List.length_drop,show 5434*(4*(k w.length+(w.length-3)+2))+38=
    deadline k w.length by unfold deadline;omega] at g
  rw [code,ForwardLoom.Switch.Cascade.fromWord]
  exact g

theorem silent (g : ¬Halts next target.marked (initial program w)) :
    ∀ t,¬alarm.fires (run ((code k).row w) t) :=
  fun t h => g ((detector k w).mpr ⟨t,h⟩)

theorem empty : ∀ t,¬alarm.fires (run ((code k).row []) t) :=
  silent k [] (vacant 0)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade
