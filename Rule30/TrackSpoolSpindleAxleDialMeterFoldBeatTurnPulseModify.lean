import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseProgram
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnCause

/-!
Lift the eastern-source intervention to the live two-bit timer.
The pre-existing register is preserved to the cut. The alternate
pulse then controls the same physical write process.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open Bank (Mark)
open Stock (checkpoint)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5600

variable {z a : Row} {i e j : Int} {x y b p d v : Bool} {n k m T L t r : Nat}
  {s : State} {u : ListOf}

theorem Loaded.later (h : Loaded z s n v) (l : k≤n)
    (q : Below a (frame z (age k)) 405) (g : Pending a 201 (wait (128*m) d) true) :
    At a 201 (128*m) d ∧ Has (frame a 102) 6 51 (exec s k).seed := by
  have w := Turn.later h.1 (k:=128*k) (by omega)
  rw [←Ruler.add,show 12+96*(128*k)=age k by unfold age;omega] at w
  have f := ongoing (Guard.Octet.start h.1) h.2 l
  rw [←Ruler.add,←Ruler.add,show 12+(102+12288*k)=age k+102 by unfold age;omega,Ruler.add] at f
  refine ⟨⟨?_,g⟩,?_⟩
  · intro i u
    rw [q _ (by omega)]
    exact w.1 i u
  intro i u
  rw [f i u,frame,frame]
  symm
  exact light_cone (fun _ _ t=>q _ (by omega))

theorem sameCheck (z : Row) (j : Int) (T t : Nat) (i : Int) (d p : Bool) (r : Nat) :
    Agree (checkpoint (patch z p) j T t i d r) (checkpoint z j T t i d r) 11 := by
  have a : Agree (Stock.home (patch z p) j T) (Stock.home z j T) (Stock.shift j T+11) := by
    intro m l
    rw [Stock.home,view,Stock.home,view,distant _ _ _ (by omega)]
  intro m l
  rw [checkpoint,view,checkpoint,view,Guard.same a _ _ _ _ _ (by omega)]

theorem fresh (h : Mark z T t L i b) (g : Rule30.Pulse.Blank z e) (o : 0≤e)
    (a : ∀d,0≤Meter.count u d) (l : 0<u.length) (w : Row) (p x y d : Bool) :
    let s := coupled z w e T u p x y
    let k := Stock.round T
    let c := checkpoint s (Stock.port T u.length) (Stock.start T u.length)
      t i d (age k)
    let m := Stock.polls T u.length-k+(Meter.count u d).toNat
    At c 201 (128*m) (Meter.value u d) ∧
      Has (frame c 102) 6 51 (exec (init p x y) k).seed := by
  obtain ⟨f,r,u0,n⟩ := Stock.space T l
  have q : Stock.port T u.length≤e := by omega
  have j := h.early
  have c := h.place
  obtain ⟨v,r0⟩ := across h.boot 128 u (a b)
  have b' := Guard.sentAt (m:=128) h (a d) f (by unfold age;omega) r
  have u' := Stock.revise (Stock.clear g o T u) q (Zero.pending r0) v
    (by omega) (by omega) r b' w x y
  have z0 := (linked g o h.boot (a b) w p x y).run.start
  exact z0.later (by omega) (Stock.saved _ (by omega) (by omega) _ _)
    (u'.east (fun _ e=>sameCheck _ _ _ _ _ _ _ _ _ (by omega)))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
