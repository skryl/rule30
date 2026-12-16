import Rule30.QueueVetoChorusRaw

/-! The ordinary Penta appointments are retained, including every
earlier head and empty ray. Only the extra Vane strip is independent
of the private appointment. -/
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
open Penta.Chorus (device deadline place pin rank ray shift status)
open TrackOrigin (board)

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool) (H : Nat)

def panel := install (deadline H) (device c p w n r e H)
def time := Penta.Chorus.tick c p w n r e
def offset := shift c p w n r e H+279
def boundary := place H (time c p w n r e)+279

theorem connected (l : time c p w n r e≤H) :
    Wire (device c p w n r e H) H (time c p w n r e) (status p w n e) := by
  have s : Penta.Chorus.Slot H (time c p w n r e) := ⟨l,Penta.Chorus.hour ..⟩
  refine ⟨s,Penta.Chorus.Slot.cover _ _,?_⟩
  rw [device,time,Penta.Chorus.Slot.same]
  exact Penta.Chorus.valid ..

theorem retained (l : time c p w n r e≤H) (j u : Nat) (v : j≤rank n e) :
    let q := (board c w).tap j
    run (panel c p w n r e H) u (q+↑u+offset c p w n r e H)=
    run (Penta.Observer.row c w) u (q+↑u) := by
  intro q
  have g := connected c p w n r e H l
  have a : ray c w n e≤q := by
    rcases Nat.eq_or_lt_of_le v with rfl|z
    · exact Int.le_refl _
    exact Int.le_of_lt ((board c w).decreasing z)
  have h : 2-↑(deadline H)+↑u≤q+↑u+shift c p w n r e H := by
    have b := g.slot.fits.1
    unfold time at b
    unfold Penta.Chorus.shift Penta.Chorus.delta pin
    omega
  rw [panel,offset,←Int.add_assoc,rays g.input.toReadyAt _ _ h]
  exact Penta.Chorus.retained c p w n r e H j u v

theorem raw (l : time c p w n r e≤H) :
    run (panel c p w n r e H) (time c p w n r e) (boundary c p w n r e H)=true ↔
      status p w n e :=
  (connected c p w n r e H l).captured

theorem latch (l : time c p w n r e≤H) (dense : Bool) :
    reports (panel c p w n r e H) dense ↔ status p w n e :=
  (connected c p w n r e H l).input.correct dense

theorem flipped (l : time c p w n r e≤H) (dense : Bool) :
    reports (DoubleRelay.Bobbin.Track.Quiet.Beam.veto (panel c p w n r e H)
      (time c p w n r e) (boundary c p w n r e H)) dense ↔ ¬status p w n e :=
  (connected c p w n r e H l).rawVeto dense

theorem eastern (i : Int)
    (h : boundary c p w n r e H-↑(time c p w n r e)≤i)
    (z : 281-↑(deadline H)≤i)
    (a : (↑(TrackOrigin.tag c w).length:Int)+1+offset c p w n r e H<i) :
    panel c p w n r e H i=false := by
  rw [panel,install,if_neg (by omega),device,Penta.Chorus.mount,Pin.install,
    if_neg (by unfold boundary time at h;omega),Penta.Chorus.source,Beam.east,
    Penta.Observer.row,TrackOrigin.literalRow]
  apply TrackOrigin.tail
  unfold offset Penta.Chorus.shift at a
  omega

end Rule30.QueueVeto.Chorus
