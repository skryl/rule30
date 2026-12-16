import Rule30.TrackDuetEncoding

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open ForwardLoom.Spur (heads)
open Queue (skip production)
open TrackChorus (A Heard)

open TrackClock (accepts gap strobes)

def Stop (x : Row) (n : Nat) :=
  TrackNeedle.First (fun i => x (↑(edge i))=true) 0 n

def commands (P : CTS.Program) (x : Row) (n : Nat) :=
  pulse P (tape x n) x (edge n)

noncomputable def screen (P : CTS.Program) (x : Row) (n : Nat) :=
  before x (commands P x n)

def Raised (P : CTS.Program) (x : Row) := ∃n,Stop x n ∧ Alarm (screen P x n)

variable {P : CTS.Program} {u : Word} {x : Row} (q : Ongoing P u) (r : Loaded x u)

include q r in
theorem command : commands P x u.length=plan P u := by
  rw [commands,r.2.2.1,dates q r.1 r.2.1]

include q r in
theorem showing : screen P x u.length=before x (plan P u) := by
  rw [screen,command q r]

include q r in
theorem samePrefix (k t : Nat) (a : t≤commands P x u.length (k+1)) :
    replay x (controller P (tape x u.length) x (edge u.length) k).dates k t=
      screen P x u.length t := by
  rw [command q r] at a
  rw [showing q r,r.2.2.1]
  exact saved (schedule P u) (accurate q r.1 r.2.1 k).1 x a

include q r in
theorem within (k : Nat) :
    let f := screen P x u.length
    let D := commands P x u.length
    base f (unit k)≤D k ∧ D k+offset f (unit k)<D (k+1) := by
  rw [command q r]
  have a := margin P u k
  have b := bound (screen P x u.length) (unit k)
  have c := early q k
  have d := wide k
  dsimp only [base]
  unfold scale at a
  unfold blockTime at *
  omega

include q r in
theorem measuredHere (k : Nat) :
    let f := screen P x u.length
    let D := commands P x u.length
    read f (edge u.length) (unit k) (D k)=heads P u k ∧
      sample x (edge u.length) (controller P (tape x u.length) x (edge u.length) k) k=
        read f (edge u.length) (unit k) (D k) := by
  rw [showing q r,command q r,r.2.2.1]
  dsimp only
  rw [measured q r.1 r.2.1]
  exact ⟨rfl,exactSample q r.1 r.2.1 (accurate q r.1 r.2.1 k)⟩

include q r in
theorem marker (k : Nat) :
    Mark (screen P x u.length) k ↔ accepts (gap (strobes P u) k) := by
  rw [showing q r,mark (schedule P u) r.1,equivalent (q _)]

include q r in
theorem listen (k : Nat) :
    Hit (screen P x u.length) k ↔ TrackClock.hit (strobes P u) k := by
  simp only [Hit,marker q r,TrackClock.hit]

include r in
theorem length (P : CTS.Program) :
    Raised P x ↔ Alarm (screen P x u.length) := by
  constructor
  · rintro ⟨n,e,c⟩
    rwa [e.unique r.2.2.2] at c
  exact fun c => ⟨_,r.2.2.2,c⟩

end Rule30.TrackDuet
