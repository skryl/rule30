import Rule30.WatchMotionCheck
import Rule30.FiveFormula

/-!
Two permutations of five moving words. Each operation returns a
word of the original family with every upper suffix allowed.
-/
namespace Rule30.Watched.Control.Motion.Quint

abbrev State := Fin 5

def word : State → Nat
  | 0 => 0x72df0265d8d07c792c0480073757
  | 1 => 0xab6772d7226de9366eb3397c353f
  | 2 => 0x48b227e4a24332ffac0480073757
  | 3 => 0xb8099b829a7b87926eb3397c353f
  | _ => 0xd0dc6ec00797fb4890fc80073757

def Holds (x : Nat) (i : State) := x%2^112=word i

inductive Command
  | swap | rotate
  deriving DecidableEq, Repr

def act : Command → State → State
  | .swap,i => [1,0,3,2,4][i.val]!
  | .rotate,i => [3,4,1,0,2][i.val]!

def packet : Command → Program
  | .swap => stage 0 0 0 0 5 ++ stage 48 272646610616303 0 0 21
  | .rotate => stage 0 0 0 0 3 ++ stage 48 246169868270975 0 0 21

def cert (o : Command) (i : State) (limit : Nat) :=
  check limit 112 (· == word (act o i)) (packet o) ⟨112,[word i]⟩

theorem certified {x limit : Nat} {i : State} {o : Command}
    (a : cert o i limit=true) (h : Holds x i) :
    legal (packet o) x=true ∧ Holds (result (packet o) x) (act o i) := by
  obtain ⟨b,c⟩ := sound (x:=x) (p:=⟨112,[word i]⟩) (List.mem_singleton.mpr h) a
  exact ⟨b,beq_iff_eq.mp c⟩

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

private theorem swap0 : cert .swap 0 3=true := by decide +kernel
private theorem swap1 : cert .swap 1 3=true := by decide +kernel
private theorem swap2 : cert .swap 2 5=true := by decide +kernel
private theorem swap3 : cert .swap 3 3=true := by decide +kernel
private theorem swap4 : cert .swap 4 3=true := by decide +kernel

private theorem rotate0 : cert .rotate 0 3=true := by decide +kernel
private theorem rotate1 : cert .rotate 1 4=true := by decide +kernel
private theorem rotate2 : cert .rotate 2 3=true := by decide +kernel
private theorem rotate3 : cert .rotate 3 3=true := by decide +kernel
private theorem rotate4 : cert .rotate 4 4=true := by decide +kernel

theorem correct {x : Nat} {i : State} (h : Holds x i) (o : Command) :
    legal (packet o) x=true ∧ Holds (result (packet o) x) (act o i) := by
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=
    (show ∀ j : State,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i
  cases o
  · rcases v with rfl|rfl|rfl|rfl|rfl
    · exact certified swap0 h
    · exact certified swap1 h
    · exact certified swap2 h
    · exact certified swap3 h
    · exact certified swap4 h
  · rcases v with rfl|rfl|rfl|rfl|rfl
    · exact certified rotate0 h
    · exact certified rotate1 h
    · exact certified rotate2 h
    · exact certified rotate3 h
    · exact certified rotate4 h

end Rule30.Watched.Control.Motion.Quint
