import Rule30.CompassQueueFlareThreeSource
import Rule30.CompassQueueFlareThreeCode

/-! The first three data bits occur only in three live Queue taps.
The controller receives the suffix, with an optional delay based
on length. No false alarm is possible on any finite input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
open Pulse (Word)
open CTS (initial next)
open ForwardLoom.Switch (Command build applyTo)
open ForwardLoom.Switch.Three (program target value)
open Prefix (alarm)

def gate (u : Word) : Command
  | .first => if u.length%3=2 then .first else .second
  | .second => .second
  | .third => .first

def letter (j : Nat) (b : Bool) : Command := fun s => if j%3=2 ∧ b=true then .first else s

def commands (j : Nat) : Word → List Command
  | [] => []
  | b::w => letter j b::commands (j+1) w

def hold (k : Nat) := List.replicate k (id : Command)
def script (k : Nat) (u : Word) := hold k++gate u::id::commands 3 u
def ops (k : Nat) (u : Word) := build (script k u)
def code (k : Nat → Nat) := ForwardLoom.Switch.Three.code (fun u => ops (k u.length) u)
def deadline (k : Nat → Nat) (n : Nat) := 21736*(k n+n+2)+39

theorem neutral (k : Nat) (z : ForwardLoom.Switch.State) : (hold k).foldl applyTo z=z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hold,List.replicate_succ,List.foldl_cons];exact ih

theorem size (j : Nat) (u : Word) : (commands j u).length=u.length := by
  induction u generalizing j with
  | nil => rfl
  | cons b w ih => simp [commands,ih]

theorem accept (j : Nat) (u : Word) (z : ForwardLoom.Switch.State) :
    (commands j u).foldl applyTo z=.first ↔ z=.first ∨ Seen 2 j u := by
  induction u generalizing j z with
  | nil => simp [commands,Seen]
  | cons b u ih =>
    rw [commands,List.foldl_cons,ih,applyTo,letter,Seen]
    by_cases h : j%3=2 ∧ b=true <;> simp only [h,if_true,if_false] <;> simp_all [or_assoc]

theorem letters (k : Nat) (u : Word) : (ops k u).length=4*(k+u.length+2) := by
  rw [ops,ForwardLoom.Switch.length,script,List.length_append,hold,List.length_replicate,
    List.length_cons,List.length_cons,size]
  omega

theorem enough (k : Nat) (u : Word) : ForwardLoom.Switch.Three.Enough (ops k u) := by
  rw [ForwardLoom.Switch.Three.Enough,letters];omega

theorem compiled (k : Nat) (a b c : Bool) (u : Word) :
    (ops k u).foldl ForwardLoom.Switch.act (value a b c)=.first ↔ Hit a b c u := by
  rw [ops,ForwardLoom.Switch.effect,script,List.foldl_append,neutral,
    List.foldl_cons,List.foldl_cons,accept,applyTo,applyTo]
  cases a <;> cases b <;> cases c <;> by_cases e : u.length%3=2 <;>
    simp [Hit,value,gate,e]

variable (k : Nat → Nat) (a b c : Bool) (u : Word)

theorem detector : alarm.eventually ((code k).row (a::b::c::u)) ↔ Hit a b c u := by
  exact (ForwardLoom.Switch.Three.detected (fun v => ops (k v.length) v) a b c u (enough ..)).trans
    (compiled ..)

theorem positive (h : Hit a b c u) :
    Flare.first ((code k).row (a::b::c::u)) (deadline k u.length) := by
  have g := (ForwardLoom.Switch.Three.report _ a b c (enough (k u.length) u)).1
    ((compiled ..).mpr h)
  rw [letters,show 5434*(4*(k u.length+u.length+2))+39=deadline k u.length by
    unfold deadline;omega] at g
  rw [code,ForwardLoom.Switch.Three.encoded]
  exact g

theorem exact (e : Supported u) :
    Halts next target.marked (initial program (a::b::c::u)) ↔
      alarm.eventually ((code k).row (a::b::c::u)) := by
  rw [detector,language _ _ _ _ e]

theorem short : ¬alarm.eventually ((code k).row [a,b,false]) := by
  rw [detector]
  simp [Hit,Seen]

theorem safe (w : Word) (g : ¬Halts next target.marked (initial program w)) :
    ¬alarm.eventually ((code k).row w) := by
  match w with
  | [] => exact short k false false
  | [x] => exact short k x false
  | [x,y] => exact short k x y
  | x::y::z::v =>
    intro f
    obtain ⟨i,_,p⟩ := sound x y z v ((detector ..).mp f)
    exact g ⟨i,p⟩

theorem silent (w : Word) (g : ¬Halts next target.marked (initial program w)) :
    ∀ t,¬alarm.fires (run ((code k).row w) t) := fun t h => safe k w g ⟨t,h⟩

theorem empty : ∀ t,¬alarm.fires (run ((code k).row []) t) :=
  fun t h => short k false false ⟨t,h⟩

theorem generated (l : u.length%3=2) (e : ¬Seen 2 3 u) :
    let w := false::true::false::u
    (∀ i<u.length+3,¬target.marked (iterateSource next (initial program w) i)) ∧
    target.marked (iterateSource next (initial program w) (u.length+3)) ∧
    Flare.first ((code k).row w) (deadline k u.length) := by
  refine ⟨beforeEnd _ _ u e,?_,positive k _ _ _ _ (.inr (.inr ⟨l,rfl,rfl⟩))⟩
  rw [atEnd _ _ l,first]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
