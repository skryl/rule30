import Rule30.CompassBellCrestHead

/-!
There is only one possible alarm date in the interval occupied by
a fixed rear. It is its right endpoint. Moving the rear for an append
strictly increases this endpoint.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def rank (B j : Nat) (w : Word) := B+j+w.length-1

def due (a : Nat) := 13*size a

def terminal (p : Target) (j : Nat) (w : Word) :=
  armed p j=true ∧ w=[true]

variable (B : Nat) (p : Target) (j : Nat) (b : Bool) (w : Word)

theorem lower :
    8*size (B+j+w.length)+size (B+j) ≤ date B p j (b::w) := by
  induction w generalizing b j with
  | nil =>
    have h := charge p j b none
    dsimp only at h
    have l : 9≤body p j [b]+1 := by rw [body,List.head?_nil,body];omega
    rw [List.length_nil,Nat.add_zero,date]
    have a := Nat.mul_le_mul_left (size (B+j)) l
    omega
  | cons a u ih =>
    have r := advance B p j b (a::u)
    have v := ih (j+1) a
    have g := span B p j b (a::u)
    rw [List.length_cons,show B+j+(u.length+1)=B+(j+1)+u.length by omega]
    rw [←Nat.add_assoc B,grow] at v g
    rw [←Nat.add_assoc B]
    have f := charge p j b (some a)
    have z : pop B p j b (a::u) ≤size (B+j)*21 :=
      Nat.mul_le_mul_left _ (f.2.2.1 (by simp))
    omega

theorem upper :
    date B p j (b::w)≤due (B+j+w.length) ∧
    (date B p j (b::w)=due (B+j+w.length) ↔ terminal p j (b::w)) := by
  induction w generalizing b j with
  | nil =>
    have h := charge p j b none
    have l := h.2.2.2.1 rfl
    dsimp only at l h
    rw [date,body,List.head?_nil,body,List.length_nil,Nat.add_zero,due,
      Nat.mul_comm 13]
    refine ⟨Nat.mul_le_mul_left _ (by omega),?_⟩
    simp only [terminal,List.cons.injEq,and_true]
    rw [←l.2]
    constructor
    · intro e
      have q := Nat.eq_of_mul_eq_mul_left (Port.Signal.positive _) e
      omega
    intro f
    exact congrArg (fun n => size (B+j)*n) (show _=13 by omega)
  | cons a u ih =>
    have r := advance B p j b (a::u)
    have v := (ih (j+1) a).1
    have g := (span B p j b (a::u)).1
    have f := Port.Signal.positive (B+j)
    rw [List.length_cons,show B+j+(u.length+1)=B+(j+1)+u.length by omega]
    simp only [terminal,List.cons.injEq,reduceCtorEq,and_false,iff_false]
    omega

theorem ceiling (ne : w≠[]) :
    due (rank B j w)<2*date B p j w ∧
    date B p j w≤due (rank B j w) ∧
    (date B p j w=due (rank B j w) ↔ terminal p j w) := by
  cases w with
  | nil => contradiction
  | cons a u =>
    rw [rank,List.length_cons,show B+j+(u.length+1)-1=B+j+u.length by omega]
    refine ⟨?_,upper ..⟩
    have h := lower B p j a u
    have g := Port.Signal.positive (B+j)
    unfold due
    omega

theorem deadline (a : Nat) : due (a+1)=64*due a := by
  unfold due
  rw [grow]
  omega

theorem later (v : Word) (ne : v≠[]) : date B p j w<date B p j (w++v) := by
  have e : w++v≠[] := by simp [ne]
  have g := (ceiling B p j _ e).1
  have l := Port.Signal.bigger (show B+j≤rank B j (w++v) by
    have n : 0<v.length := List.length_pos_iff.mpr ne
    rw [rank,List.length_append]
    omega)
  cases w with
  | nil =>
    rw [date,body,Nat.zero_add,Nat.mul_one]
    unfold due at g
    omega
  | cons a u =>
    have b := (upper B p j a u).1
    have m := Port.Signal.bigger (show B+j+u.length+1≤rank B j (a::u++v) by
      rw [rank,List.length_append,List.length_cons]
      have n : 0<v.length := List.length_pos_iff.mpr ne
      omega)
    rw [grow] at m
    unfold due at g b
    omega

theorem proceeds : date B p j w<date B p (j+1) (nextWord p j w) := by
  cases w with
  | nil =>
    have a := Port.Signal.positive (B+j)
    rw [date,body,nextWord,date,body,←Nat.add_assoc B,grow]
    omega
  | cons a u =>
    have f := advance B p j a u
    have g := (span B p j a u).1
    have z := Port.Signal.positive (B+j)
    rw [nextWord]
    by_cases e : emit p j a=[]
    · rw [e,List.append_nil];omega
    exact Nat.lt_trans (by omega) (later B p (j+1) u _ e)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
