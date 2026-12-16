import Rule30.TrackFlagStation
import Rule30.ForwardLoomB75DiagonalStation
import Rule30.CompassPulseMask
import Rule30.TrackBeaconTwo

/-! Install a literal binary tape and a finite work word east of the flag.
The stationary command and western exterior are fixed across all inputs.
At the first turn one initial bit controls admission exactly. -/
namespace Rule30.TrackFlag
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

open TrackChime.Cycle (clock location)
open ForwardLoom.B75
open TrackBeacon (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2000000

structure Mount where
  x : Row
  q : Nat
  armed : Schedule.Armed q x
  d : Nat
  dark : ∀i : Int,↑d<i → x i=false

namespace Mount
variable (a : Mount)

def stride := 2*Schedule.round a.q

theorem width : 2097152≤a.stride := by
  unfold stride Schedule.round Schedule.period
  omega

theorem returns : ∀i : Int,↑a.d≤i → frame a.x a.stride i=a.x i := by
  intro i h
  exact (Rotor.Front.Pair.Compass.Pulse.dark (j:=i) (fun j v => a.dark j (by omega)) _).1

def device : Clock := clock a.x (Schedule.round a.q) a.stride 0 a.d
  (Schedule.active a.armed) (Nat.le_refl _) a.returns

theorem lower (j : Nat) : -↑(a.stride*2^j:Nat)-↑a.stride≤a.device.tap j := by
  have e := location 0 j (Schedule.active a.armed) (Nat.le_refl a.stride) a.returns
  simpa only [stride,Int.natCast_mul] using e.resolve_right (by omega)

theorem upper (j : Nat) : a.device.tap j≤↑a.d := by
  change (a.d:Int)-↑(a.device.distance j)≤_
  omega

theorem physical (n : Nat) : a.device.row n=frame a.x (a.stride*n) := rfl

end Mount

def tape (u : Word) : Row := fun i => (u[i.toNat]?).getD false

def arranged (q : Nat) (b : Bool) (u y : Word) :=
  Diagonal.station (Schedule.control q 0) (tape (u++y++[true])) 0 b

theorem prepared (q : Nat) (b : Bool) (u y : Word) : Schedule.Armed q (arranged q b u y) :=
  Diagonal.installed _ _ _ _ (by decide)

theorem readAt (q : Nat) (b : Bool) (u y : Word) (j : Nat) :
    arranged q b u y (13243+j)=((u++y++[true])[j]?).getD false := by
  rw [arranged,Diagonal.beyond _ _ _ _ _ (by omega)]
  simp [tape]

def scheduled (q : Nat) (b : Bool) (u y : Word) : Mount where
  x := arranged q b u y
  q := q
  armed := prepared q b u y
  d := 13243+u.length+y.length
  dark := by
    intro i l
    let j := (i-13243).toNat
    have z : i=13243+↑j := by unfold j;omega
    have e : (u++y++[true]).length≤j := by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    rw [z,readAt,List.getElem?_eq_none e]
    rfl

theorem literal (q : Nat) (b : Bool) (u y : Word) (j : Nat) (l : j<u.length) :
    (scheduled q b u y).x (13243+j)=u[j] := by
  rw [show (scheduled q b u y).x=arranged q b u y from rfl,readAt,List.append_assoc,
    List.getElem?_append_left l,List.getElem?_eq_getElem l]
  rfl

theorem adjacent (q : Nat) (u y : Word) (j : Int) :
    (scheduled q false u y).x j≠(scheduled q true u y).x j ↔ j=34 :=
  Diagonal.single ..

theorem pickup (q : Nat) (b : Bool) (u y : Word) :
    run (scheduled q b u y).x 13577 17=b := by
  have g := Schedule.loaded (prepared q b u y) 0
  have r := Diagonal.prepared (Schedule.control q 0) (tape (u++y++[true])) 0 b
  have e := Diagonal.sharedInput g r (by rw [Schedule.reg];decide)
  exact e.trans (Diagonal.choice (Schedule.control q 0) (tape (u++y++[true])) 0 b)

abbrev mount := scheduled 0

theorem first (b : Bool) (u y : Word) :
    run (mount b u y).x 1048576 11=b := by
  have q := station (mount b u y).armed 1
  apply Bool.eq_iff_iff.mpr
  rw [show 1048576=1048576*1 from rfl,q.2]
  constructor
  · rintro ⟨n,l,h⟩
    rw [show n=0 by omega] at h
    exact (pickup 0 b u y).symm.trans h
  intro h
  exact ⟨0,by decide,(pickup 0 b u y).trans h⟩

end Rule30.TrackFlag
