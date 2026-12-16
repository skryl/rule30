import Rule30.CopperChimeCycle

/-! The only positive-index opening with zero age modulo 13 is the genuine first zero of a generated 0110. This includes every loader, every other offset, and empty continuations. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
def tape (i : Nat) := (current p w i).tape
def Flagged (i : Nat) := ∃j, i=command j ∧ Prism.Mark p w j

theorem stage (j : Nat) :
    (Prism.stream p w j=[] ∧ halted (current p w (block j))) ∨
      current p w (block j)=packet p j (Prism.stream p w j) := by
  induction j with
  | zero => exact .inr (start p w)
  | succ j ih =>
    rw [show block (j+1)=block j+12 by unfold block;omega,transition,Prism.stream]
    rcases ih with ⟨e,h⟩|a
    · rw [e,Siren.freeze h];exact .inl ⟨rfl,h⟩
    rw [a]
    cases Prism.stream p w j with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons d v => exact .inr (cycle p j d v)

theorem loaded {j : Nat} {a : Cell} {u : Tape} (h : Prism.stream p w j=a::u) :
    current p w (block j)=packet p j (a::u) := by
  rcases stage p w j with ⟨e,_⟩|e
  · rw [h] at e;contradiction
  rw [e,h]

theorem atPin {j : Nat} {a : Cell} {u : Tape} (h : Prism.stream p w j=a::u) :
    tape p w (command j)=bridge a++spell (u++early p j a) := by
  rw [tape,show command j=block j+6 by unfold command block;omega,
    transition,loaded p w h,middle];rfl

theorem segment (j d : Nat) (l : d<12) :
    age (block j+d) (tape p w (block j+d))%13=0 ↔ Prism.Mark p w j ∧ d=6 := by
  rw [tape,transition,Prism.Mark]
  rcases stage p w j with ⟨e,h⟩|a
  · rw [Siren.freeze h,show (current p w (block j)).tape=[] from h,phase,e]
    simp [body]
  rw [a]
  cases Prism.stream p w j with
  | nil =>
    have e : halted (packet p j []) := rfl
    rw [Siren.freeze e,phase];simp [packet,cfg,spell,body]
  | cons b u =>
    obtain ⟨z,h⟩ := interior p j b u d (Nat.le_of_lt l)
    rw [h]
    change age _ ((letter b).drop d++spell z)%13=0 ↔ _
    rw [precise _ _ _ l];simp

theorem firstTail : tape p w 1=[false]++spell (plain w) := by
  have e : rule p (0%span p)=[] := slot p 0 0 (by decide)
  change (CTS.next (cfg p 0 (true::false::spell (plain w)))).tape=_
  rw [step,e];simp [cfg]

theorem slotTest (i : Nat) :
    (i>0 ∧ age i (tape p w i)%13=0) ↔ Flagged p w i := by
  constructor
  · rintro ⟨v,h⟩
    by_cases r : i=1
    · subst i
      rw [phase,firstTail,suffix] at h;contradiction
    let j := (i-2)/12
    let d := (i-2)%12
    have f : i=block j+d := by unfold block j d;omega
    rw [f,segment p w j d (by unfold d;omega)] at h
    exact ⟨j,by unfold command;unfold block at f;omega,h.1⟩
  rintro ⟨j,rfl,e⟩
  rw [show command j=block j+6 by unfold command block;omega,
    segment p w j 6 (by decide)]
  exact ⟨by omega,e,rfl⟩

end Rule30.Copper.Chime
