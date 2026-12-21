import Rule30.LampStopCarrier29PairSenseTouchRun

/-! One changed decision changes bank selection and propagates through any later physical count program. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Twist.Sense.Touch
open Rearm (carrier preload Machine arm_read)
open Rearm.Select (join)
abbrev Script := Rearm.Select.Word

theorem diverted {x : Row} {n k : Nat} {s : RingScan.Tape} (a : List Command)
    (h : Machine x n k (setup a s)) :
    frame x 68 (-↑(n+97:Nat))=decide (0<k) ∧
    Machine (frame (override x n (decide (0<k))) (ticks a-68)) (n+address a)
      (2*result (!decide (0<k)) a) s := by
  obtain ⟨z,i,d⟩ := active (s:=payload a ((adjustment a).install
      (preload (carrier 0 (29*a.length)) s))) h
  refine ⟨z,?_⟩
  have q := complete a (by omega) i d
  have t := (adjustment a).run (s:=preload (carrier 0 (29*a.length)) s) q
  rw [action,equalizer,(size a).1,(size a).2] at t
  have g := t.live
  rw [Nat.mul_add] at g
  have f := Rearm.common t.space g t.west
  rw [←Ruler.add,←Ruler.add,←Ruler.add,
      show 190+(untilRelease a+(976*a.length+29*a.length))=ticks a-68 by
        unfold untilRelease ticks;omega,
      show n+352+(199+2488*a.length)+1430*a.length=n+address a by unfold address;omega] at f
  exact f

def stage (w : List Bool) (u : Script) (a : List Command) (v : Script) :=
  frame (Rearm.Select.row w (join u (join (bank a) v))) (Fan.base w+u.time)

def testBit (w : List Bool) (u : Script) := decide (0<u.action (w.count true))

def trial (w : List Bool) (u : Script) (a : List Command) (v : Script) :=
  override (stage w u a v) (port w+u.size) (testBit w u)

theorem pin (w : List Bool) (u : Script) (a : List Command) (v : Script) :
    frame (stage w u a v) 68 (-↑(port w+u.size+97:Nat))=testBit w u := by
  have h := u.run (s:=(bank a).install (v.install (fun _ => false))) (arm_read w _)
  have r := (diverted (s:=v.install (fun _ => false)) a h).1
  rw [stage,Ruler.add]
  rw [←show decide (0<u.action (w.count true))=testBit w u from rfl,←r]
  apply Ruler.same (a:=-↑(port w+u.size+97:Nat))
  · apply Ruler.same
    · apply Ruler.same
      · intro j l
        exact if_neg (by
          change ¬j≤ -↑(port w+(u.size+(551+3918*a.length+v.size)):Nat)
          omega)
  · omega

theorem after (w : List Bool) (u : Script) (a : List Command) (v z : Script) :
    Arrival (frame (trial w u a (join v z)) (ticks a-68+v.time))
      (port w+u.size+address a+v.size) 0 (29*v.action (2*result (!testBit w u) a)) := by
  let t := (join v z).install (fun _ => false)
  have h := u.run (s:=(bank a).install t) (arm_read w _)
  have q := (diverted (s:=t) a h).2
  have r := v.run (s:=z.install (fun _ => false)) q
  rw [Ruler.add]
  apply Meter.same r.live
  apply Ruler.same
  apply Ruler.same
  intro j l
  rw [trial,override,override,Quad.Pulse.Beat.Toggle.Meet.force,Quad.Pulse.Beat.Toggle.Meet.force]
  by_cases d : j= -↑(port w+u.size+97:Nat)
  · rw [if_pos d,if_pos d];rfl
  rw [if_neg d,if_neg d,stage,Ruler.add]
  apply Ruler.same (a:=(1:Int)-↑(port w+u.size+address a+v.size:Nat))
  · apply Ruler.same
    · apply Ruler.same
      · intro i e
        exact if_neg (by
          change ¬i≤ -↑(port w+(u.size+(address a+(v.size+z.size))):Nat)
          omega)
  · exact l

end Twist.Sense.Touch
end Rule30.LampStop.Carrier29.Pair
