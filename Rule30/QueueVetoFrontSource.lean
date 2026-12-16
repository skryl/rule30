import Rule30.QueueVetoFrontTrain

/-! Only the amount of leading padding changes. It ensures
that the second generated head lies strictly west of the
entire moving train. Its command number is fixed by length. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)

def pad (n : Nat) := 4*n+2
def frontPad (n : Nat) := 2*pad n
def length (n : Nat) := frontPad n+Parity.count n
def command (n : Nat) := frontPad n+Parity.finish n
def rank (n : Nat) := command n+1

theorem geometry (n : Nat) :
    command n=16*n+16 ∧ length n=14*n+12 ∧ crown n=↑(rank n) := by
  unfold rank command length frontPad pad crown Parity.finish Parity.size Parity.count
  unfold edge
  omega

variable (w : Word) (b : Bool)

def data := Parity.copies (frontPad w.length)++Parity.input w b
def current := state program (data w b)

theorem size : (data w b).length=length w.length := by
  rw [data,List.length_append,Parity.copies,List.length_replicate,Parity.lengthInput]
  rfl

theorem skip : current w b (frontPad w.length)=first (Parity.input w b) := by
  have p := Parity.clear false (frontPad w.length) (Parity.input w b)
  have q : odd (frontPad w.length)=false := by simp [odd,frontPad]
  rw [q] at p
  exact p

theorem previous (k : Nat) :
    current w b (frontPad w.length+k)=Parity.current w b k := by
  rw [current,state,plus]
  change iterateSource CTS.next (current w b (frontPad w.length)) _=_
  rw [skip]
  rfl

theorem generated : current w b (length w.length)=first (Parity.produced w b) := by
  rw [length,previous,Parity.generated]

theorem completed : current w b (command w.length)=first (Parity.result (bit w b)) := by
  rw [command,previous,Parity.completed]

theorem drain (h : bit w b=false) : CTS.halted (current w b (command w.length+1)) := by
  rw [command,Nat.add_assoc,previous]
  exact Parity.drain w b h

private theorem permanent {s : CTS.Config program} {i j : Nat} (l : i≤j)
    (h : CTS.halted (iterateSource CTS.next s i)) :
    CTS.halted (iterateSource CTS.next s j) := by
  rw [show j=i+(j-i) by omega,plus]
  generalize e : iterateSource CTS.next s i=v at *
  have u : CTS.next v=v := by
    cases v with
    | mk p w =>
      change w=[] at h
      rw [h]
      rfl
  induction (j-i) with
  | zero => exact h
  | succ t ih => rw [iterateSource,u];exact ih

theorem alive : live program (data w b) (command w.length+1) := by
  intro i l h
  have z : CTS.halted (current w b (command w.length)) := permanent (by omega) h
  rw [completed] at z
  cases a : bit w b <;> rw [a] at z <;> exact List.cons_ne_nil _ _ z

theorem productive (h : bit w b=true) (i : Nat) : ¬CTS.halted (current w b i) := by
  intro g
  have z : CTS.halted (current w b (frontPad w.length+i)) := permanent (by omega) g
  rw [previous] at z
  exact Parity.productive w b h i z

theorem halting : Halts CTS.next CTS.halted (first (data w b)) ↔ bit w b=false := by
  cases h : bit w b
  · exact iff_of_true ⟨_,drain w b h⟩ rfl
  exact iff_of_false (fun ⟨i,f⟩ => productive w b h i f) (by decide)

end Rule30.QueueVeto.Frontier
