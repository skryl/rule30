import Rule30.QueueDialPinPath
import Rule30.PentaCM

/-! The pair 01 occurs at exactly one scheduled command if the queue empties, including at the first appointment for an empty input. The observation schedule remains external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

local notation "flow" => HiddenTile.Ivy.Fifo.line

def signal (x : Row) (n t : Nat) :=
  run x t (↑t+clock.tap (3*n+1))=false ∧ run x t (↑t+clock.tap (3*n+2))=true

theorem paired (x : Row) (n t : Nat) :
    signal x n t ↔ sample x t (3*n)=none := by
  unfold signal sample
  cases run x t (↑t+clock.tap (3*n+1)) <;> cases run x t (↑t+clock.tap (3*n+2)) <;>
    simp [answer]

def report (p : CTS.Program) (x : Row) (size n t : Nat) :=
  (∃r,path p x size n t r) ∧ signal x n t

def event (p : CTS.Program) (x : Row) (size t : Nat) := ∃n,report p x size n t

variable (p : CTS.Program) (w : Word)

theorem exactReport (n t : Nat) :
    report p (seed w) w.length n t ↔
      (∀i<n,flow p w i≠[]) ∧ flow p w n=[] ∧ body w+t=2^(3*n)*4 := by
  rw [report,paired]
  constructor
  · rintro ⟨⟨r,q⟩,f⟩
    obtain ⟨h,g⟩ := sound p w _ _ _ q
    rw [input p w g,List.head?_eq_none_iff] at f
    exact ⟨h,f,by rw [g.1,f];rfl⟩
  rintro ⟨g,e,h⟩
  obtain ⟨s,r,q⟩ := reaches p w n g
  have y := (sound p w n s r q).2
  have a : body w+s=2^(3*n)*4 := by rw [y.1,e];rfl
  obtain rfl := Nat.add_left_cancel (h.trans a.symm)
  exact ⟨⟨r,q⟩,by rw [input p w y,e];rfl⟩

theorem unique {n m s t : Nat} (a : report p (seed w) w.length n s)
    (b : report p (seed w) w.length m t) : n=m ∧ s=t := by
  obtain ⟨l,h,g⟩ := (exactReport p w n s).mp a
  obtain ⟨r,f,k⟩ := (exactReport p w m t).mp b
  have z : n=m := Nat.le_antisymm (Nat.le_of_not_gt (fun i => l m i f))
    (Nat.le_of_not_gt (fun i => r n i h))
  subst m
  exact ⟨rfl,Nat.add_left_cancel (g.trans k.symm)⟩

def halts := ∃t,event p (seed w) w.length t

theorem byEmpty (n : Nat) (e : flow p w n=[]) : halts p w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀i<n,flow p w i≠[]
    · obtain ⟨t,r,q⟩ := reaches p w n h
      exact ⟨t,n,⟨r,q⟩,(paired ..).mpr (by rw [input p w (sound p w _ _ _ q).2,e];rfl)⟩
    have s : ∃i,i<n ∧ flow p w i=[] := by
      apply Classical.byContradiction
      intro a
      exact h fun i f l => a ⟨i,f,l⟩
    obtain ⟨i,f,l⟩ := s
    exact ih i f l

theorem empties : halts p w ↔ ∃n,flow p w n=[] := by
  constructor
  · rintro ⟨t,n,h⟩
    exact ⟨n,((exactReport p w n t).mp h).2.1⟩
  rintro ⟨n,e⟩
  exact byEmpty p w n e

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (Penta.CM.input a s) ↔ Two.CM.Terminates a s :=
  (empties ..).trans (Penta.CM.terminates a s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
