import Rule30.CompassBellCrestRisePowers
import Rule30.CompassBellCrestChainBefore

/-!
The marked command is the delimiter one, four cells from the end
of its generation. The cumulative source command number is a
comparison theorem. It is absent from the physical installer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Plan (Target)
open Aligned (colours)
open CTS (Config)

def prior (u : Word) := body u ++ [false,false]
def queue (w : Word) (d : Nat) := target.source (current w d)
def startAt (w : Word) : Nat → Nat
  | 0 => 0
  | d+1 => startAt w d+(queue w d).tape.length

def observed (w : Word) := iterateSource CTS.next (CTS.initial target.prog (seed w))
def command (w : Word) (d : Nat) := startAt w d + ((queue w d).tape.length-4)

theorem delimiter (p : Bool) (w : Word) :
    target.mark∉colours target (phase p) (prior w) ∧
      Aligned.shift target (phase p) (prior w).length=
        target.inc (target.inc (phase (parity p w))) := by
  induction w generalizing p with
  | nil => cases p <;> decide
  | cons b w ih =>
    have letter :
        target.mark∉colours target (phase p) (token b) ∧
        Aligned.shift target (phase p) (token b).length=phase (!p) := by
      cases p <;> cases b <;> decide
    rw [show prior (b::w)=token b++prior w from List.append_assoc ..,Aligned.split,
      letter.2,List.mem_append,not_or,List.length_append,parity]
    refine ⟨⟨letter.1,(ih (!p)).1⟩,?_⟩
    rw [←(ih (!p)).2,←letter.2]
    apply Fin.ext
    simp only [Aligned.shift,Nat.mod_add_mod,Nat.add_assoc]

theorem arrival (w : Word) (d : Nat) : observed w (startAt w d)=queue w d := by
  induction d with
  | zero => exact (target.source_start _).symm
  | succ d ih =>
    rw [observed,startAt,Chain.plus (p:=target),
      show iterateSource CTS.next _ (startAt w d)=_ from ih]
    rw [queue,queue,show current w (d+1)=target.advance (current w d) from Aligned.more ..]
    exact (target.pass_spec _).1

variable {w : Word} {d : Nat}

theorem past (g : Ready w d) (j : Nat) (h : j<startAt w d) :
    ¬target.marked (observed w j) := by
  induction d generalizing j with
  | zero => rw [startAt] at h;omega
  | succ d ih =>
    by_cases l : j<startAt w d
    · exact ih (fun i v => g i (by omega)) _ l
    rw [startAt] at h
    rw [show j=startAt w d+(j-startAt w d) by omega,observed,Chain.plus (p:=target),
      show iterateSource CTS.next _ (startAt w d)=_ from arrival w d]
    intro m
    have u : target.during (queue w d) (queue w d).tape.length := ⟨_,by omega,m⟩
    exact g d (by omega) ((target.pass_spec _).2.mpr u)

theorem atEnd (g : FirstPass w d) :
    Chain.First target (queue w d) ((queue w d).tape.length-4) := by
  obtain ⟨u,b,_⟩ := checkpoint (w:=w) (d:=d) g.1
  have p := (parityTest b).mp g.2
  have a := delimiter false u
  rw [p] at a
  have t := Chain.last target (phase false) (prior u) [false,false,false] a.1 a.2
  have e : queue w d=⟨phase false,prior u++[true,false,false,false]⟩ := by
    rw [queue,Target.source,b.1,b.2,prior,List.append_assoc];rfl
  rw [e]
  simp only [List.length_append,List.length_cons,List.length_nil,
    show (prior u).length+4-4=(prior u).length by omega]
  exact t

theorem firstCommand (g : FirstPass w d) :
    Chain.First target (CTS.initial target.prog (seed w)) (command w d) := by
  have e := atEnd g
  rw [Chain.First,command,Chain.plus (p:=target),
    show iterateSource CTS.next _ (startAt w d)=_ from arrival w d]
  refine ⟨?_,e.2⟩
  intro i l
  by_cases h : i<startAt w d
  · exact past g.1 _ h
  rw [show i=startAt w d+(i-startAt w d) by omega,Chain.plus (p:=target),
    show iterateSource CTS.next _ (startAt w d)=_ from arrival w d]
  exact e.1 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
