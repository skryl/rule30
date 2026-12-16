import Rule30.QueueVetoChorusPanel

/-! One fixed western extension for every input at a given public
slot and retry. The prepared Penta device farther east still has a
private calibration. -/
namespace Rule30.QueueVeto.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackChime
open DoubleRelay.Bobbin.Track (Quiet.Beam)
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Quick.Seven.Library.Steer.Back (forward predecessor repair restore)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000
open Penta.Chorus (deadline budget status)
open Penta.Binary (source)

variable (w : Word) (n r : Nat) (e : Bool) (P : Penta.Tape)

def appointment := time (source P) (source P) (w.take (n+1)) n r e
def junction := Penta.Chorus.place (budget n r P) (appointment w n r e P)+279
def due := deadline (budget n r P)
def row := install (due n r P) (Penta.Chorus.installation w n r e P)

theorem room : appointment w n r e P≤budget n r P :=
  Penta.Chorus.room _ _ _ _ _ _ _ (List.length_take_le ..)

theorem live :
    Wire (Penta.Chorus.installation w n r e P) (budget n r P)
      (appointment w n r e P) (status (source P) w n e) := by
  have g := connected (source P) (source P) (w.take (n+1)) n r e _ (room w n r e P)
  refine ⟨g.slot,g.port,?_⟩
  rw [Penta.Chorus.installation,appointment,g.active]
  cases e
  · simp only [status,if_false,Bool.false_eq_true,
      Penta.Chorus.samePrefix w n P (Nat.lt_succ_self n)]
  simp only [status,if_true,←List.head?_eq_none_iff,
    Penta.Chorus.samePrefix w n P (Nat.lt_succ_self n)]

theorem commonSource (v : Word) (f : Bool) (u : Nat) (l : u<due n r P) (i : Int) (h : i≤281) :
    run (row w n r e P) u i=run (row v n r f P) u i :=
  identical (live w n r e P).input.toReadyAt (live v n r f P).input.toReadyAt l i h

theorem universalWest :
    ∃ a p,0<p ∧ a+p≤2^(2*(due n r P+1+1034844+2097152)) ∧
      ∀(u : Word)(f : Bool),HiddenTile.Birch.Exterior (row u n r f P) a p := by
  obtain ⟨a,p,l,h,g⟩ := exterior (covered (live [] n r false P).input.toReadyAt)
  refine ⟨a,p,l,h,?_⟩
  intro u f k
  have d : 0<due n r P := by unfold due deadline;omega
  have eq (i : Int) (z : i≤281) : row u n r f P i=row [] n r false P i :=
    commonSource _ _ _ _ _ _ _ 0 d _ z
  rw [eq _ (by omega),eq _ (by omega)]
  exact g _

theorem east :
    ∃ j,∀ i : Int,j≤i → row w n r e P i=false := by
  let c := source P
  let v := w.take (n+1)
  let H := budget n r P
  let q := offset c c v n r e H
  let j := max ((281:Int)-↑(deadline H)) (max (boundary c c v n r e H-↑(time c c v n r e))
    ((↑(TrackOrigin.tag c v).length:Int)+2+q))
  refine ⟨j,?_⟩
  intro i l
  unfold j q at l
  exact eastern c c v n r e H i (by omega) (by omega) (by omega)

theorem tapeCorrect (dense : Bool) :
    reports (row w n r e P) dense ↔ status (source P) w n e :=
  (live w n r e P).input.correct dense

theorem tapeVeto (dense : Bool) :
    reports (DoubleRelay.Bobbin.Track.Quiet.Beam.veto
      (row w n r e P) (appointment w n r e P) (junction w n r e P)) dense ↔
      ¬status (source P) w n e :=
  (live w n r e P).rawVeto dense

theorem tapeHeld (dense : Bool) (i : Nat) :
    test count dense (row w n r e P) (due n r P+i+lag) ↔
      status (source P) w n e ∧ ∃k,i=2097152*k :=
  (live w n r e P).trace dense i

end Rule30.QueueVeto.Chorus
