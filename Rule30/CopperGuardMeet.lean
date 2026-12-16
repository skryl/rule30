import Rule30.CopperPadResult
import Rule30.WatchHeadCanalNeedleReject

/-!
At Binary strobe 111 the fourth commands of two distinct executions
meet. Both tapes then consist only of generated symbols. Their
heads differ, and their one-cell tails agree.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live plus)
open Pulse (Word)

def program : CTS.Program := ⟨3,by decide,fun i =>
  if i.val=0 then [true,true] else if i.val=1 then [] else [false,true]⟩
def input (b : Bool) : Word := if b then [true,true,false] else [true]
def first (b : Bool) := CTS.initial program (input b)
def current (b : Bool) := state program (input b)
def stamp (b : Bool) := Queue.Binary.elapsed program (input b)
def time (b : Bool) (i : Nat) := 4*stamp b i

theorem writes (b : Bool) :
    (current b 1).tape=(input b).drop 1++[true,true] ∧
    (current b 2).tape=(current b 1).tape.drop 1 ∧
    (current b 3).tape=(current b 2).tape.drop 1++(if b then [] else [false,true]) ∧
    (current b 3).tape=[b,true] := by cases b <;> decide +kernel

theorem generated (b : Bool) : (current b 3).tape=[b,true] := (writes b).2.2.2

theorem common (b : Bool) :
    stamp b 0=0 ∧ stamp b 1=(if b then 97 else 25) ∧
    stamp b 2=(if b then 99 else 27) ∧ stamp b 3=111 := by
  cases b <;> decide +kernel

theorem meet (b : Bool) : time b 3=444 := by rw [time,(common b).2.2.2]

theorem empty : CTS.halted (current false 5) := rfl
theorem drained : time false 5=604 := rfl

theorem active : live program (input false) 5 := by
  have z : ∀ i : Fin 5, (current false i.val).tape≠[] := by decide +kernel
  exact fun i h => z ⟨i,h⟩

theorem cycle : current true 15=current true 9 := rfl

theorem recurring (j : Nat) : current true (15+j)=current true (9+j) := by
  have h := cycle
  unfold current state at *
  rw [plus,plus _ 9 j,h]

theorem stays (i : Nat) : ¬CTS.halted (current true i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i<15
    · have v : ∀ j : Fin 15, (current true j.val).tape≠[] := by decide +kernel
      exact v ⟨i,e⟩
    rw [show i=15+(i-15) by omega,recurring]
    exact ih _ (by omega)

theorem lives (b : Bool) (i : Nat) (g : b=true ∨ i≤5) :
    live program (input b) i := by
  cases b
  · exact fun j h => active j (by simp at g;omega)
  exact fun j _ => stays j

theorem stops (b : Bool) :
    Halts CTS.next CTS.halted (first b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨5,empty⟩ rfl
  exact iff_of_false (fun ⟨j,h⟩ => stays j h) (by decide)

end Rule30.Copper.GuardMeet
