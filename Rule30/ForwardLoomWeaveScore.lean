import Rule30.ForwardLoomWeaveRoute
import Rule30.ForwardLoomWeaveRow

/-! A literal tests the current bit. A separator flips it. The two
literals consume equal space and have the same effect on the idle clock.
Their transit times differ by 34 ticks, with sign set by the current bit. -/
namespace Rule30.ForwardLoom.Weave
open Block
open Ruler (frame)

abbrev Script := List (Option Bool)

def triple (a : Bool) := if a then [turn,weigh,turn] else [weigh,turn,turn]

def command : Option Bool → List Block
  | none => [turn]
  | some a => triple a

def program (w : Script) := w.flatMap command

def update : Option Bool → Bool → Bool
  | none, s => !s
  | some _, s => s

def clock : Option Bool → Nat
  | none => 954
  | some _ => 2969

def points : Option Bool → Bool → Nat
  | none, _ => 0
  | some a, s => (a==s).toNat

def value : Script → Bool → Bool
  | [], s => s
  | a::w, s => value w (update a s)

def score : Script → Bool → Nat
  | [], _ => 0
  | a::w, s => points a s+score w (update a s)

def base : Script → Nat
  | [] => 0
  | a::w => clock a+base w

theorem triple_size (a : Bool) :
    width (triple a)=3885 ∧ offset (triple a)=91 := by cases a <;> decide

theorem action (a : Option Bool) (s : Bool) :
    state (command a) s=update a s ∧
    wait s+time (command a) s=clock a+34*points a s+wait (update a s) := by
  cases a with
  | none => cases s <;> decide
  | some a => cases a <;> cases s <;> decide

theorem read (w : Script) (s : Bool) :
    state (program w) s=value w s ∧
    duration (program w) s=base w+34*score w s+wait (value w s) := by
  induction w generalizing s with
  | nil => simp [program,duration,time,state,score,base,value]
  | cons a w ih =>
    have f := ih (update a s)
    have g := action a s
    rw [show program (a::w)=command a++program w from rfl,
      duration,time_add,state_add,g.1,f.1,value,score,base]
    unfold duration at f
    exact ⟨rfl,by omega⟩

def closed (w : Script) := program w++[erase]

theorem normalized (w : Script) (s : Bool) :
    state (closed w) s=false ∧ duration (closed w) s=1697+base w+34*score w s := by
  have h := read w s
  have g (c : Bool) : state [erase] c=false ∧ wait c+time [erase] c=1697 := by
    cases c <;> decide
  rw [closed,state_add,duration,time_add,h.1]
  have z := g (value w s)
  unfold duration at h
  exact ⟨z.1,by omega⟩

theorem prefix_bit {x : Row} {j : Int} {u v : Script} {s : Bool}
    (h : Loaded x j (closed (u++v))) (a : x (j+957)=s) :
    Hot (frame x (base u+34*score u s+wait (value u s)))
      (j-↑(width (program u))) (value u s) (closed v) := by
  rw [show closed (u++v)=program u++closed v by
    simp [closed,program,List.flatMap_append,List.append_assoc]] at h
  rw [←(read u s).2,←(read u s).1]
  exact h.cross a

end Rule30.ForwardLoom.Weave
