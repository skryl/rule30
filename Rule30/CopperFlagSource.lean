import Rule30.CopperFlagQuiet

/-! For these two tapes the first generated 0110, the first read of 0110
and exhaustion are equivalent events at three distinct commands. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open State

variable (n : Nat)

theorem carried (i : Nat) (l : i<pass n) :
    ¬CTS.halted (current n false (stage n+i)) ∧
    ¬guarded (current n false (stage n+i)) := by
  have g : (current n false (stage n)).tape=made n := by rw [written];rfl
  have k : (current n false (stage n)).tape.length=pass n := by rw [g,lengthMade]
  have e : (iterateSource CTS.next (current n false (stage n)) (pass n)).tape=mark++data n := by
    have v := generated n false
    rw [current,state,count,plus] at v
    rw [current,state,v];rfl
  rw [current,state,plus]
  refine ⟨survives (current n false (stage n)) _ (by rw [k];exact l),
    noFront (current n false (stage n)) (pass n) k.symm (mark++data n) e ?_ i l⟩
  rw [g,scanned,scanMade,show (mark++data n).take 3=[false,true,true] from rfl]
  unfold endState;split <;> decide

theorem clear (b : Bool) (i : Nat) (l : i<count n) :
    ¬CTS.halted (current n b i) ∧ ¬guarded (current n b i) := by
  cases b with
  | true => exact ⟨(liveLong _ _).1,fun h => (liveLong _ _).2 (atFront h)⟩
  | false =>
    by_cases u : i<stage n
    · exact ⟨survives (CTS.initial program (input n false)) _ (by
        change i<(input n false).length;rw [lengthInput];exact u),
        fun h => beforeStage _ _ _ (by omega) (atFront h)⟩
    rw [show i=stage n+(i-stage n) by omega]
    exact carried n _ (by unfold count at l;omega)

theorem firstHead : guarded (current n false (count n)) := by
  rw [generated]
  exact ⟨data n,rfl⟩

theorem notYet (i : Nat) (l : i<stop n+2) : ¬CTS.halted (current n false i) := by
  by_cases p : i<count n
  · exact (clear _ _ _ p).1
  by_cases q : i<stop n
  · rw [show i=count n+(i-count n) by omega,current,state,plus]
    apply survives (current n false (count n))
    rw [generated]
    change i-count n<(produced n false).length
    rw [lengthProduced];unfold stop at q;omega
  rcases (show i=stop n ∨ i=stop n+1 by omega) with rfl|rfl
  · rw [last];exact fun h => List.cons_ne_nil _ _ h
  rw [current,successor,←current,last]
  exact fun h => List.cons_ne_nil _ _ h

theorem outcome (b : Bool) :
    let s := CTS.initial program (input n b)
    (Halts CTS.next CTS.halted s ↔ b=false) ∧
    (Halts CTS.next detected s ↔ b=false) ∧
    (Halts CTS.next guarded s ↔ b=false) := by
  cases b with
  | false =>
    have e : CTS.halted (current n false (stop n+2)) := by rw [empty];rfl
    exact ⟨iff_of_true ⟨_,e⟩ rfl,iff_of_true ⟨_,(firstGeneration n).1⟩ rfl,
      iff_of_true ⟨_,firstHead n⟩ rfl⟩
  | true =>
    exact ⟨iff_of_false (fun ⟨i,h⟩ => (liveLong _ _).1 h) (by decide),
      iff_of_false (fun ⟨i,h⟩ => (liveLong _ _).2 h) (by decide),
      iff_of_false (fun ⟨i,h⟩ => (liveLong _ _).2 (atFront h)) (by decide)⟩

end Rule30.Copper.Flag
