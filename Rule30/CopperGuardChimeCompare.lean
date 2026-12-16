import Rule30.CopperGuardChimeOrder

/-!
A fixed four-label comparator. The real Track program is the fixed
universal one. The actual load uses both counters, while the reference
uses only the second counter. No condition on their relative order
appears in the installation.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin

def compare : Fin 4 → Two.Instr (Fin 4) := fun i =>
  if i=0 then .decX 1 2 else
  if i=1 then .decY 0 3 else
  if i=2 then .incY 2 else .halt

def start (x y : Nat) : Two.Config (Fin 4) := ⟨0,x,y⟩
def holds (x y : Nat) (j : Nat) :=
  Two.stopped compare (iterateSource (Two.step compare) (start x y) j)

theorem repeats_live (y j : Nat) :
    iterateSource (Two.step compare) ⟨2,0,y⟩ j=⟨2,0,y+j⟩ := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [iterateSource,show Two.step compare ⟨2,0,y⟩=⟨2,0,y+1⟩ from rfl,ih]
    congr 1
    omega

theorem time_exact (x y j : Nat) : holds x y j ↔ y<x ∧ 2*y+2≤j := by
  induction y generalizing x j with
  | zero =>
    cases x with
    | zero =>
      cases j with
      | zero => exact iff_of_false (fun h => nomatch h) (by omega)
      | succ j =>
        rw [holds,iterateSource,show Two.step compare (start 0 0)=⟨2,0,0⟩ from rfl,repeats_live]
        exact iff_of_false (fun h => nomatch h) (by omega)
    | succ x =>
      match j with
      | 0 => exact iff_of_false (fun h => nomatch h) (by omega)
      | 1 => exact iff_of_false (fun h => nomatch h) (by omega)
      | j+2 =>
        have a : Two.stopped compare ⟨3,x,0⟩ := rfl
        rw [holds,iterateSource,iterateSource,
          show Two.step compare (Two.step compare (start (x+1) 0))=⟨3,x,0⟩ from rfl,
          Two.fixed a]
        exact iff_of_true a (by omega)
  | succ y ih =>
    cases x with
    | zero =>
      cases j with
      | zero => exact iff_of_false (fun h => nomatch h) (by omega)
      | succ j =>
        rw [holds,iterateSource,show Two.step compare (start 0 (y+1))=⟨2,0,y+1⟩ from rfl,
          repeats_live]
        exact iff_of_false (fun h => nomatch h) (by omega)
    | succ x =>
      match j with
      | 0 => exact iff_of_false (fun h => nomatch h) (by omega)
      | 1 => exact iff_of_false (fun h => nomatch h) (by omega)
      | j+2 =>
        have e : holds (x+1) (y+1) (j+2) ↔ holds x y j := Iff.rfl
        rw [e,ih]
        omega

theorem outcome (x y : Nat) :
    Halts (Two.step compare) (Two.stopped compare) (start x y) ↔ y<x := by
  constructor
  · rintro ⟨j,h⟩
    exact ((time_exact x y j).mp h).1
  intro h
  exact ⟨_,(time_exact x y _).mpr ⟨h,Nat.le_refl _⟩⟩

end Rule30.Copper.GuardChime
