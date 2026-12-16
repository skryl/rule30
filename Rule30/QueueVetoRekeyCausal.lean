import Rule30.QueueVetoRekeyBoard

/-! The actual, possibly rekeyed computation reaches the chosen command
before its pulse. The contact date computed from the original residue
is unchanged if recomputed entirely on the installed orbit. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
open Rotor.Front.Pair.Compass.Queue.Flare
open Penta.Chorus (deadline place Slot delta mount)
open Ruler (frame)

open TagRelay.Apex.Beacon.Long (test count)
variable (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat)
variable (clock : 2∣q.P)
include clock

theorem together (v : Word) (z u : Nat) (l : u<dueAt p q k r) (j : Int) (a : j≤281) :
    run (row p q w s k r) u j=run (row p q v z k r) u j :=
  Chorus.identical (linked p q w s k r clock).input.toReadyAt
    (linked p q v z k r clock).input.toReadyAt l j a

theorem shared :
    ∃a b,0<b ∧ a+b≤2^(2*(dueAt p q k r+1+1034844+2097152)) ∧
      ∀v z,HiddenTile.Birch.Exterior (row p q v z k r) a b := by
  obtain ⟨a,b,l,u,h⟩ := Chorus.exterior (Chorus.covered
      (linked p q [] 0 k r clock).input.toReadyAt)
  refine ⟨a,b,l,u,?_⟩
  intro v z i
  have d : 0<dueAt p q k r := by unfold dueAt deadline;omega
  have e (j : Int) (l : j≤281) : row p q v z k r j=row p q [] 0 k r j :=
    together p q v z k r clock [] 0 0 d j l
  rw [e _ (by omega),e _ (by omega)]
  exact h i

variable (known : Loaded q w s) (live : line p w k≠[])
include known live

theorem recomputed :
    choose p k r (readAt (opening p q (back p q w s k r) w.length k)%period k)=
      pick p q w s k r := by
  rw [equivalent known (retained p q w s k r clock) (Nat.le_refl k) live]
  rfl

theorem repeated :
    q.after (back p q w s k r) (pick p q w s k r) (q.tap (rank k))=
      head q (back p q w s k r) (opening p q (back p q w s k r) w.length k) :=
  retry known (retained p q w s k r clock) (Nat.le_refl k) live _ (rightPhase ..)

theorem delayed (l : w.length≤k+1) :
    q.P*readAt (opening p q (back p q w s k r) w.length k)+1<whenRaw p q w s k r :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
    (late known (retained p q w s k r clock) l live r) (q.e.positive _)) _

theorem generated : output p q w s k r=true ↔ (line p w k).head?=some true := by
  rw [output,←retained p q w s k r clock k (Nat.le_refl k),
    repeated p q w s k r clock known live,
    literal known (retained p q w s k r clock) (Nat.le_refl k) live]
  cases (line p w k).head? with
  | none => decide
  | some d => cases d <;> decide

theorem fired :
    run (row p q w s k r) (whenRaw p q w s k r) (boundary p q w s k r)=true ↔
      (line p w k).head?=some true :=
  (linked p q w s k r clock).captured.trans (generated p q w s k r clock known live)

theorem detection (dense : Bool) :
    Chorus.reports (row p q w s k r) dense ↔ (line p w k).head?=some true :=
  ((linked p q w s k r clock).input.correct dense).trans
    (generated p q w s k r clock known live)

theorem reversed (dense : Bool) :
    Chorus.reports (DoubleRelay.Bobbin.Track.Quiet.Beam.veto
      (row p q w s k r) (whenRaw p q w s k r) (boundary p q w s k r)) dense ↔
      (line p w k).head?≠some true :=
  ((linked p q w s k r clock).rawVeto dense).trans (not_congr (generated p q w s k r clock known live))

theorem recorded (dense : Bool) (i : Nat) :
    test count dense (row p q w s k r) (dueAt p q k r+i+Chorus.lag) ↔
      (line p w k).head?=some true ∧ ∃j,i=2097152*j :=
  ((linked p q w s k r clock).trace dense i).trans
    (and_congr_left fun _ => generated p q w s k r clock known live)

end Rule30.QueueVeto.Rekey
