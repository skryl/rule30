import Rule30.TransitFilmPair
import Rule30.TransitDriftQueue
import Rule30.TransitDriftRing

/-!
Unmarked or nonhalting representatives for the two physical layouts.
Each agrees with a specified time shift of its master trajectory on
the nonpositive right-moving coordinates, for all physical ticks.
-/
namespace Rule30.Transit.Film
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)

def Quiet (x : Row) (F : Row → Prop) (s : Nat) :=
  ∃ y, F y ∧ ∀ t j, j≤(0:Int) → frame y t j=frame x (s+t) j

namespace Binary
open Drift.Binary (load off)
open Queue (repeatOne stamp)
open Queue.Alarm (seed stamped orbit)

def times := [449,3393,2497,3521,26945,19777,27969,18881,27073,19905,28097,215361]

theorem quiet (s : Nat) (a : s∈times) : Quiet seed off s := by
  have w : ∃ v : Word, true∈v ∧ s=stamp repeatOne v := by
    simp [times] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨[true],by decide,by rw [stamped];decide⟩
    · exact ⟨[false,true],by decide,by rw [stamped];decide⟩
    · exact ⟨[true,false],by decide,by rw [stamped];decide⟩
    · exact ⟨[true,true],by decide,by rw [stamped];decide⟩
    · exact ⟨[false,false,true],by decide,by rw [stamped];decide⟩
    · exact ⟨[false,true,false],by decide,by rw [stamped];decide⟩
    · exact ⟨[false,true,true],by decide,by rw [stamped];decide⟩
    · exact ⟨[true,false,false],by decide,by rw [stamped];decide⟩
    · exact ⟨[true,false,true],by decide,by rw [stamped];decide⟩
    · exact ⟨[true,true,false],by decide,by rw [stamped];decide⟩
    · exact ⟨[true,true,true],by decide,by rw [stamped];decide⟩
    · exact ⟨[false,false,false,true],by decide,by rw [stamped];decide⟩
  obtain ⟨v,u,rfl⟩ := w
  refine ⟨load v,⟨v,u,rfl⟩,?_⟩
  intro t j _
  rw [frame,load,orbit,Int.add_sub_cancel]

end Binary

namespace Hex
open Drift.Hex (off reports)
open HeadPilot (flat)
open Plan (pilot)
open CTS (next initial)

private theorem cycle (w : Word) (a b : Nat) (u : 0<b)
    (e : iterateSource next (initial pilot.prog w) (a+b)=
      iterateSource next (initial pilot.prog w) a)
    (f : ∀ t : Fin (a+b), ¬pilot.marked (iterateSource next (initial pilot.prog w) t.val)) :
    ¬reports w := by
  rintro ⟨t,p⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases k : t<a+b
    · exact f ⟨t,k⟩ p
    have add (c : CTS.Config pilot.prog) (m n : Nat) :
        iterateSource next c (m+n)=iterateSource next (iterateSource next c n) m := by
      induction n generalizing c with
      | zero => rfl
      | succ n h => exact h _
    rw [show t=t-(a+b)+(a+b) by omega,add,e,←add] at p
    exact ih _ (by omega) p

def times := [417,6497,6561,103841,104673,1662177,1662241,26581473]

theorem quiet (s : Nat) (a : s∈times) : Quiet flat off s := by
  have w : ∃ v : Word, ¬reports v ∧ s=32*Ring.launch 0 v+1 := by
    simp [times] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨[],Ring.miss,by decide⟩
    · exact ⟨[false],Drift.Hex.single,by decide⟩
    · exact ⟨[true],Drift.Hex.one,by decide⟩
    · exact ⟨[false,false],cycle _ 2 1 (by decide) rfl
        (by unfold Plan.Target.marked;decide +kernel),by decide⟩
    · exact ⟨[false,true],Drift.Hex.pair,by decide⟩
    · exact ⟨[false,true,false],cycle _ 1 6 (by decide) rfl
        (by unfold Plan.Target.marked;decide +kernel),by decide⟩
    · exact ⟨[true,true,false],cycle _ 0 6 (by decide) rfl
        (by unfold Plan.Target.marked;decide +kernel),by decide⟩
    · exact ⟨[true,false,false,false],cycle _ 4 6 (by decide) rfl
        (by unfold Plan.Target.marked;decide +kernel),by decide⟩
  obtain ⟨v,u,rfl⟩ := w
  refine ⟨Ring.code.row v,⟨v,u,rfl⟩,?_⟩
  intro t j l
  rw [Ring.encoded,Ring.row,HeadPilot.live,←Ruler.add,HeadPilot.lower _ _ l]

end Hex
end Rule30.Transit.Film
