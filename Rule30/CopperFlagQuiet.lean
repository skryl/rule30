import Rule30.CopperFlagScan

/-! No 0110 occurs anywhere on the long tape, even during its perpetual
seven-command write cycle. This exclusion needs no phase restriction. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open State

theorem atFront {w : Word} (h : front w) : carries w := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨[],v,rfl⟩

variable (n : Nat)

theorem noLong (i : Nat) (u : i≤count n) :
    ¬detected (current n true i) := by
  have l : (input n true).length=count n := lengthInput _ _
  have e : (current n true (count n)).tape=(input n true).drop (count n)++made n := by
    rw [generated,←l,List.drop_length,List.nil_append];rfl
  refine noCopy (CTS.initial program (input n true)) (count n) (Nat.le_of_eq l.symm)
    (made n) e ?_ i u
  change scan init (input n true++made n)≠bad
  rw [scanned,scanInput,made,scanned,show scan one lead=one from rfl,scanData]
  unfold endState;split <;> decide

theorem noDrain (i : Nat) (u : i≤pass n) :
    ¬detected (current n true (count n+i)) := by
  have l : (current n true (count n)).tape.length=pass n := by
    rw [generated];exact lengthMade _
  have e : (iterateSource CTS.next (current n true (count n)) (pass n)).tape=
      (current n true (count n)).tape.drop (pass n)++carrier := by
    rw [show iterateSource CTS.next (current n true (count n)) (pass n)=
      current n true (stop n) by rw [current,state,state,stop,plus],
      last,←l,List.drop_length,List.nil_append];rfl
  rw [current,state,plus]
  refine noCopy (current n true (count n)) (pass n) (Nat.le_of_eq l.symm) carrier e ?_ i u
  rw [generated]
  change scan init (made n++carrier)≠bad
  rw [scanned,scanMade]
  unfold endState;split <;> decide

theorem ongoing (i : Nat) (u : stop n≤i) :
    ¬CTS.halted (current n true i) ∧ ¬detected (current n true i) := by
  let j := (i-stop n)/7
  let r := (i-stop n)%7
  have f : r<7 := by unfold r;omega
  rw [show i=stop n+7*j+r by unfold j r;omega,current,state,plus]
  change ¬CTS.halted (iterateSource CTS.next (current n true (stop n+7*j)) r) ∧
    ¬detected (iterateSource CTS.next (current n true (stop n+7*j)) r)
  rw [recycle]
  exact ⟨survives _ _ f,noCopy (cfg 5 carrier) 7 (Nat.le_refl 7) carrier
    (by rw [repeatCarrier];rfl) (by decide) r (by omega)⟩

theorem liveLong (i : Nat) :
    ¬CTS.halted (current n true i) ∧ ¬detected (current n true i) := by
  by_cases h : stop n≤i
  · exact ongoing _ _ h
  by_cases g : i<count n
  · exact ⟨survives (CTS.initial program (input n true)) i
      (by change i<(input n true).length;rw [lengthInput];exact g),
      noLong _ _ (by omega)⟩
  have p : i-count n<pass n := by unfold stop at h;omega
  have l : (current n true (count n)).tape.length=pass n := by
    rw [generated];exact lengthMade _
  rw [show i=count n+(i-count n) by omega]
  refine ⟨?_,noDrain n _ (by omega)⟩
  rw [current,state,plus]
  exact survives (current n true (count n)) _ (by rw [l];exact p)

end Rule30.Copper.Flag
