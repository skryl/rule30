import Rule30.BobbinSeamWrite

/-! Phase-four growth persists for every command in this restricted terminal family. -/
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


def Stable (w : Word) (i : Nat) :=
  (read w i).write=4 ∧ 3∉(read w i).ones ∧ (read w i).ones≠[]

structure High (w : Word) (i : Nat) (r : Digit) : Prop where
  stable : Stable w i
  head : (line source w i).head?=some true
  phaseAt : phase i=r

theorem nextHigh (s : Stable w i) (h : (line source w i).head?=some true) :
    Stable w (i+1) ∧
    (read w (i+1)).ones.length=(read w i).ones.length+(if phase i=4 then 1 else 0) := by
  cases e : line source w i with
  | nil => rw [e] at h;cases h
  | cons b v =>
    rw [e,List.head?_cons,Option.some.injEq] at h
    subst b
    obtain ⟨u,_,d⟩ := advance (w:=w) (t:=i) (m:=0) (v:=v) e
    dsimp only [Nat.add_zero] at u d
    obtain ⟨f,g,_⟩ := s
    rw [u,List.mem_cons,not_or] at g
    have z := tone (phase i) (Ne.symm g.1)
    rw [Stable,d,pop,u,f]
    simp only [next,if_neg (Ne.symm g.1)]
    simp only [List.mem_append,not_or,List.length_append,List.length_cons]
    refine ⟨⟨trivial,⟨g.2,z.1⟩,?_⟩,by omega⟩
    intro a
    have k := congrArg List.length a
    rw [List.length_append,List.length_nil] at k
    omega

theorem Stable.step (s : Stable w i) :
    Stable w (i+1) ∧ (read w i).ones.length≤(read w (i+1)).ones.length := by
  cases e : line source w i with
  | nil => exact False.elim (s.2.2 (by rw [read,e];rfl))
  | cons b v =>
    cases b
    · have d : read w (i+1)=read w i := by
        rw [read,transition _ _ e,phase.add,read,e]
        simp only [Bool.false_eq_true,if_false,List.append_nil,scan,pre,List.nil_append]
      unfold Stable at *
      rw [d]
      exact ⟨s,Nat.le_refl _⟩
    have g := nextHigh s (by rw [e];rfl)
    exact ⟨g.1,by rw [g.2];omega⟩

theorem Stable.later (s : Stable w i) (l : i≤j) :
    Stable w j ∧ (read w i).ones.length≤(read w j).ones.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact ⟨s,Nat.le_refl _⟩
  | succ k ih =>
    have r := (ih (by omega)).1.step
    exact ⟨r.1,Nat.le_trans (ih (by omega)).2 r.2⟩

theorem size (w : Word) (i : Nat) :
    (read w i).ones.length≤(line source w i).length := by
  have g (x : Word) (p : Digit) : (scan p x).ones.length≤x.length := by
    induction x generalizing p with
    | nil => exact Nat.le_refl _
    | cons b x ih =>
      have := ih (p+1)
      cases b <;> simp [scan,pre] <;> omega
  exact g _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
