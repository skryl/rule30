import Rule30.CopperFlagTape

/-! A three-symbol lookahead beyond the end of a clean tape rules out
every earlier marked head, including marks across the join. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open State

variable {p : CTS.Program} (s : CTS.Config p) (k : Nat)

theorem filled (l : k≤s.tape.length) (y : Word)
    (d : (iterateSource CTS.next s k).tape=s.tape.drop k++y)
    (i : Nat) (u : i≤k) :
    ∃z : Word,s.tape++y=s.tape.take i++(iterateSource CTS.next s i).tape++z := by
  obtain ⟨w,v,h⟩ := history s k l
  rw [d] at v
  have : y=w := List.append_cancel_left v
  obtain ⟨z,g⟩ := h i u
  rw [←this] at g
  refine ⟨z,?_⟩
  have f := List.take_append_drop i (s.tape++y)
  rw [g,List.take_append_of_le_length (by omega)] at f
  rw [List.append_assoc]
  exact f.symm

theorem noCopy (l : k≤s.tape.length) (y : Word)
    (d : (iterateSource CTS.next s k).tape=s.tape.drop k++y)
    (h : scan init (s.tape++y)≠bad)
    (i : Nat) (u : i≤k) : ¬carries (iterateSource CTS.next s i).tape := by
  obtain ⟨z,g⟩ := filled s k l y d i u
  rintro ⟨a,b,e⟩
  apply clean h
  refine ⟨s.tape.take i++a,b++z,?_⟩
  rw [g,e]
  simp [List.append_assoc]

theorem noFront (l : k=s.tape.length) (y : Word)
    (d : (iterateSource CTS.next s k).tape=y)
    (h : scan init (s.tape++y.take 3)≠bad)
    (i : Nat) (u : i<k) : ¬front (iterateSource CTS.next s i).tape := by
  obtain ⟨z,g⟩ := filled s k (by omega) y (by rw [d,l];simp) i (by omega)
  rintro ⟨b,e⟩
  apply clean h
  have r : s.tape++y.take 3=(s.tape++y).take (s.tape.length+3) := (List.take_append _).symm
  rw [r,g,e,List.append_assoc (s.tape.take i),List.append_assoc mark,
    ←List.append_assoc]
  refine ⟨s.tape.take i,((b++z).take (s.tape.length+3-(s.tape.take i++mark).length)),?_⟩
  rw [List.take_append_eq_append_take,List.take_of_length_le]
  simp [mark];omega

theorem survives (i : Nat) (u : i<s.tape.length) : ¬CTS.halted (iterateSource CTS.next s i) := by
  obtain ⟨y,h,_⟩ := history s i (Nat.le_of_lt u)
  intro g
  have v := congrArg List.length (h.symm.trans g)
  simp at v
  omega

end Rule30.Copper.Flag
