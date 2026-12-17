import Rule30.BobbinSeamBirth

/-! Arbitrarily late five-symbol births whose whole block waits arbitrarily many commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Copper.GuardDuet (Board)
open QueueVeto.Frontier.Trace (edit)

variable (A : Hinge.Test) (u : Word) {i : Nat}


theorem transition (v : Word) (c : Bool) (e : line source w j=c::v) :
    line source w (j+1)=v++(if c then birth (phase j) else []) := by
  cases c
  · exact sweep (x:=[false]) (y:=v) e
  exact (advance (m:=0) (v:=v) e).2.1

theorem crosses {f : Nat → Nat} (l : f 0≤n) (h : n<f k) :
    ∃ j,f j≤n ∧ n<f (j+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases a : f k≤n
    · exact ⟨k,a,h⟩
    exact ih (by omega)

theorem fullBirth (g : Pops.Growing w) (T L : Nat) :
    ∃ j,T<j ∧ L+1<(line source w j).length ∧
      (line source w j).head?=some true ∧ (birth (phase j)).length=5 := by
  let n := Pops.frontier w T + L + 6
  obtain ⟨k,_,h⟩ := g T n
  have bound (i : Nat) (b : i≤T) : (line source w i).length≤Pops.frontier w T := by
    have m := Pops.frontier.mono w b
    unfold Pops.frontier at *
    omega
  have a : (line source w 0).length≤n := by have := bound 0 (Nat.zero_le _); unfold n; omega
  obtain ⟨j,l,b⟩ := crosses (f:=fun i => (line source w i).length) a h
  cases e : line source w j with
  | nil => rw [Hinge.blankAt e (Nat.le_succ _),List.length_nil] at b;omega
  | cons c v =>
    rw [e,List.length_cons] at l
    rw [transition _ _ e,List.length_append] at b
    have q : (birth (phase j)).length=1 ∨ (birth (phase j)).length=5 := by
      generalize phase j = r
      decide +revert +kernel
    cases c
    · simp at b;omega
    simp only [if_true] at b
    unfold n at *
    refine ⟨j,?_,by rw [e,List.length_cons];omega,by rw [e];rfl,by omega⟩
    by_cases r : j≤T
    · have d := bound j r
      rw [e,List.length_cons] at d
      omega
    omega

theorem lateBirth (g : Pops.Growing (A.input u)) (T L : Nat) :
    ∃ j, T<Hinge.time A u j ∧ L+1<(line source (A.input u) j).length ∧
      (birth (phase j)).length=5 ∧
      ∀ r d,(birth (phase j))[r]?=some d →
        Generated A u j r (j+(line source (A.input u) j).length+r) d := by
  obtain ⟨j,m,b,h,f⟩ := fullBirth g T L
  have v (r : Nat) (d : Bool) (e : (birth (phase j))[r]?=some d) :=
    traceBirth _ _ h e rfl
  have a : Hinge.active A u j := by
    cases e : line source (A.input u) j with
    | nil => rw [e] at h;cases h
    | cons _ _ => exact fun _ l => alive _ _ e _ (by omega)
  exact ⟨j,Nat.lt_of_lt_of_le m (Hinge.elapsed _ _ a),b,f,v⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
