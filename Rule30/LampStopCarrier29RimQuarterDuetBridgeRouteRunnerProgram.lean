import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerFeedback

/-! Arbitrary finite sequences of sign-driven and
second-threshold-driven charging scripts. The guard in each block
is computed on the accumulated output of the preceding block. -/
namespace Rule30.LampStop.Carrier29.Rim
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

namespace Feedback
open Rearm (Machine)

abbrev Program := List Block

def size : Program → Nat
  | [] => 0
  | b::p => b.span+size p

def duration : Program → Nat
  | [] => 0
  | b::p => b.time+duration p

def result : Program → Nat → Nat
  | [],k => k
  | b::p,k => result p (b.result k)

def install : Program → RingScan.Tape → RingScan.Tape
  | [],s => s
  | b::p,s => b.install (install p s)

variable {p q : Program} {k n : Nat} {x : Row} {s : RingScan.Tape}

theorem through (h : Machine x n k (install p s)) :
    Machine (frame x (duration p)) (n+size p) (result p k) s := by
  induction p generalizing x n k with
  | nil => rw [duration,Ruler.origin];exact h
  | cons b p ih =>
    rw [duration,Ruler.add,size,←Nat.add_assoc,result]
    exact ih (update b h)

def script (p : Program) : Output.Script where
  size := size p
  time := duration p
  action := result p
  install := install p
  run h := through h

theorem append (p q : Program) (s : RingScan.Tape) :
    install (p++q) s=install p (install q s) := by
  induction p with
  | nil => rfl
  | cons b p ih => rw [List.cons_append,install,install,ih]

theorem visit (h : Machine x n k (install (p++q) s)) :
    Machine (frame x (duration p)) (n+size p) (result p k) (install q s) := by
  rw [append] at h
  exact through h

theorem test (d : Test) (u : List Op)
    (h : Machine x n k (install (p++⟨d,u⟩::q) s)) :
    let t := duration p+(Rearm.ticks d.lead+moment d.mode 0)
    let j := n+size p+Rearm.span d.lead+9727
    frame x t (-↑j)=d.take (result p k) := by
  dsimp only
  rw [Ruler.add]
  exact (physical d (visit h)).1

theorem charged (d : Test) (u v : List Op)
    (h : Machine x n k (install (p++⟨d,u++v⟩::q) s)) :
    let a := d.take (result p k)
    let t := duration p+(d.duration+ticks u+29*cost u a)
    frame x t (1-↑(n+size p+d.width+rays u:Nat))=(!eval u a) := by
  dsimp only
  rw [Ruler.add]
  exact marker d u v (visit h)

theorem anyTest (k : Nat) : Sensor.running true k 0=decide (0<k) :=
  Test.compare .any k

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
