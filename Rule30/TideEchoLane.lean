import Rule30.TideCursorLane
import Rule30.TideEcho
import Rule30.FlareEchoPlate

/-! The cut can be computed with two packed bit edits while proving
the alarm for a single, spatial intervention at the echo tick. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass.Queue.Flare
open Rule30.TideKernel (blocks)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 300000
variable {x : Row} {u v k a t n : Nat}

theorem echoDrive (s : Echo.Slot t u v k a) (x : Row) (w b : Bool) :
    Drives (Echo.cut (Tidepool.input x) u v a w b) ((u+v)%11) := by
  intro j
  have l := s.remote
  have e := s.aligned
  by_cases z : j≤k
  · have q := Echo.nearby (u:=u) (v:=v) (k:=j) (a:=↑a) (j:=5)
      (Tidepool.input x) w b (by omega)
    unfold Echo.later at q
    rw [q,Tidepool.neighborhood (Tidepool.pool x),Tidepool.drive,Tidepool.drive,
      show (u+v+j)%11=((u+v)%11+j)%11 by omega]
  have q := Tidepool.neighborhood (s.reset x w b) (j-k)
  rw [Echo.later,←run_add,Nat.add_sub_of_le (by omega)] at q
  rw [q,Tidepool.drive,Tidepool.drive,show (j-k)%11=((u+v)%11+j)%11 by omega]

theorem echoResult (x : Row) (l : Lane (Tidepool.input x) n) (w b : Bool)
    (s : Echo.Slot t u TideKernel.Echo.period (TideKernel.Cursor.skip (u+TideKernel.Echo.period)) a)
    (p : t%11=2) :
    let v := TideKernel.Echo.period
    let k := TideKernel.Cursor.skip (u+v)
    run (Echo.source x u v k a w b) (t-(u+v+k)) 6=
      TideKernel.Echo.result n u a t w b := by
  let v := TideKernel.Echo.period
  let k := TideKernel.Cursor.skip (u+v)
  have early : u+v+k≤t := s.timely
  have remote : 8+↑v+↑k≤(a:Int) := s.remote
  have lg : 11≤v := by unfold v;decide +kernel
  have g : Tidepool.Recovery t u (TideKernel.Cursor.skip u) a := by
    refine ⟨s.phase,?_,?_,?_⟩ <;> unfold TideKernel.Cursor.skip <;> omega
  have h := Tidepool.pool x
  have drive : Drives (Tidepool.input x) 0 := by
    intro j
    rw [Nat.zero_add,Tidepool.neighborhood h]
  have src : Lane (run (Tidepool.input x) 0) n := l
  have z := (src.blocksAt drive (by decide) (u/11)).ticks drive 0 (by omega) (u%11)
  rw [show 0+11*(u/11)+u%11=u by omega] at z
  have d : Lane (run (modified (Tidepool.input x) u a (!w)) 0)
      (TideKernel.Cursor.change (TideKernel.Cursor.ticks (blocks n (u/11)) 0 (u%11)) a (!w)) :=
    z.modifiedAt (!w) (by omega)
  have q := d.ticks (maintains h g (!w)) (u%11) (by omega) v
  rw [Nat.zero_add] at q
  have later := q.modifiedAt (a:=a+v) (w != b) (by omega)
  have cutLane : Lane (run (Echo.cut (Tidepool.input x) u v a w b) 0)
      (TideKernel.Cursor.change (TideKernel.Cursor.ticks
        (TideKernel.Cursor.change (TideKernel.Cursor.ticks (blocks n (u/11)) 0 (u%11)) a (!w))
        (u%11) v) (a+v) (w != b)) := by
    rw [run,Echo.realize,←Int.natCast_add]
    exact later
  have c := echoDrive s x w b
  have r := cutLane.ticks c ((u+v)%11) (by omega) k
  have e := r.blocksAt c (by unfold k TideKernel.Cursor.skip;omega) (TideKernel.Cursor.rounds t (u+v))
  have f := e.endBit c (by unfold k TideKernel.Cursor.skip;omega)
  rw [show 0+k+11*TideKernel.Cursor.rounds t (u+v)+2=k+(t-(u+v+k)) by
    unfold k TideKernel.Cursor.skip TideKernel.Cursor.rounds at *;omega,
    run_add _ k] at f
  exact f

end Rule30.Penta.Match.Tide
