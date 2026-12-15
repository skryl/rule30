import Rule30.CompassBellApertureSevenSoundPortEscortDouble

/-!
When the marked source has exactly one bit left at its first
mark, the first returning flag is alone. Every later contact
has at least one complete flag behind it. The receiver uses no
date for its second decision.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
open Rotor.Front.Pair.Compass
open Tide (address crest pivot spot)
open Tide.Source (packet render)
open Pulse (Word)
open Queue.Fast (Clock)

variable {p : Plan.Target} {w : Word} {i j k n : Nat} {c : Clock}

def Solo (p : Plan.Target) (w : Word) (i : Nat) :=
  Tide.Source.First p w i ∧ (Tide.Source.original p w i).tape=[true]

def index (p : Plan.Target) (i : Nat) := p.prog.size+i+1

abbrev tape (p : Plan.Target) (w : Word) (j : Nat) := Tide.Source.tape p w (Tide.command j)
abbrev ticket (p : Plan.Target) (w : Word) (c : Clock) (j n : Nat) :=
  Chorus.Ticket c (Tide.Source.rules p w) (Tide.command j) n

theorem Solo.birth (f : Solo p w i) :
    ∃k, Siren.after (Tide.Source.start p w) (Tide.Source.offset p (i+1))=packet p w k [none] ∧
      Tide.Source.tape p w (Tide.Source.offset p i+48)=Tide.Source.rest true++Tide.Source.flag ∧
      Tide.Source.tape p w (Tide.Source.offset p i+47)=true::Tide.Source.rest true := by
  obtain ⟨j,v,a,b,_,d,z⟩ := Tide.Source.generated p w f.1
  have g : true::v=[true] := (congrArg CTS.Config.tape a.symm).trans f.2
  have r : v=[] := (List.cons.inj g).2
  subst v
  refine ⟨j+1,z,d,?_⟩
  rw [Tide.Source.tape,Siren.add,b,Tide.Source.ordinary]
  rfl

theorem Solo.first (f : Solo p w i) (l : j<index p i) :
    ¬Tide.Source.Active p w j := by
  obtain ⟨k,z,_,_⟩ := f.birth
  have a := (Tide.Source.firstReceipt p w (v:=[]) (j:=k) f.1 z).2
  exact a j l

theorem Solo.packetAt (f : Solo p w i) (k : Nat) :
    ∃j,Siren.after (Tide.Source.start p w) (Tide.Source.offset p (i+1+k))=
      packet p w j (Siren.train (k+1)) := by
  induction k with
  | zero =>
    obtain ⟨j,z,_,_⟩ := f.birth
    exact ⟨j,z⟩
  | succ k ih =>
    obtain ⟨j,z⟩ := ih
    refine ⟨j+1,?_⟩
    rw [show Tide.Source.offset p (i+1+(k+1))=Tide.Source.offset p (i+1+k)+60 by unfold Tide.Source.offset;omega,
      Siren.add,z,Siren.more,Tide.Source.cycle,Siren.write,
      Siren.rear,Siren.rear k,List.append_assoc]
    rfl

theorem Solo.train (f : Solo p w i) (k : Nat) :
    tape p w (index p i+k)=crest++render (Siren.train k) := by
  obtain ⟨j,z⟩ := f.packetAt k
  rw [tape,Tide.Source.tape,show Tide.command (index p i+k)=Tide.Source.offset p (i+1+k)+1 by
      unfold Tide.command index Tide.Source.offset;omega,
    Siren.add,z,Siren.more,Tide.Source.lit]
  rfl

theorem Solo.sole (f : Solo p w i) : tape p w (index p i)=crest := by
  rw [←Nat.add_zero (index p i),f.train 0,show render (Siren.train 0)=[] from rfl,List.append_nil]

theorem Solo.longer (f : Solo p w i) (l : index p i<j) :
    ∃v,tape p w j=crest++false::v := by
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le l
  refine ⟨crest++render (Siren.train k),?_⟩
  rw [show j=index p i+(k+1) by omega,f.train,Siren.more];rfl

theorem Solo.live (f : Solo p w i) (j : Nat) : tape p w j≠[] := by
  by_cases d : j≤index p i
  · have h : tape p w (index p i)≠[] := by rw [f.sole];exact List.cons_ne_nil _ _
    exact Tide.Source.live h (Tide.command j) (by unfold Tide.command;omega)
  obtain ⟨v,z⟩ := f.longer (by omega : index p i<j)
  rw [z];exact List.cons_ne_nil _ _

theorem Solo.before (f : Solo p w i) (l : j<index p i) :
    ∃v,tape p w j=false::v := by
  have d := f.first l
  change (tape p w j).head?≠some true at d
  cases h : tape p w j with
  | nil => exact False.elim (f.live _ h)
  | cons a u =>
    rw [h] at d
    cases a with
    | false => exact ⟨_,rfl⟩
    | true => exact False.elim (d rfl)

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
