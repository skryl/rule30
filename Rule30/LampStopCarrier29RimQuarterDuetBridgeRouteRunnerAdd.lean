import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerDot

/-! A returning arithmetic instruction. A raw zero test is
available while the entire old count survives an arbitrary list of
charged rewrites. A fixed debit can be included on sufficient inputs. -/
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
set_option maxRecDepth 2300
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West)

def install (u : List Op) (s : RingScan.Tape) :=
  Pilot.setup true (Feedback.load u (Feedback.close s))

def width (u : List Op) := 2075+rays u+199
def time (u : List Op) := 1464+ticks u+144

variable {u : List Op} {s : RingScan.Tape} {x : Row} {n k d : Nat}

theorem update (h : Machine x n k (install u s)) :
    (∀j≤k,frame x (1019+29*j) (-↑(n+1492:Nat))=decide (j=k)) ∧
    Machine (frame x (time u)) (n+width u) (k+cost u true) s := by
  obtain ⟨v,_,a,b⟩ := Pilot.charges (b:=true) (s:=Feedback.load u (Feedback.close s)) h
  have g : Live (frame x 1464) (n+2075) k true (Feedback.load u (Feedback.close s)) :=
    ⟨by omega,a,b⟩
  have y := Feedback.discharge (Feedback.pass g)
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc] at y
  refine ⟨fun j l => by simpa using v j l,?_⟩
  rw [time,width,←Nat.add_assoc n,←Nat.add_assoc n]
  exact y

def script (u : List Op) : Output.Script where
  size := width u
  time := time u
  action k := k+cost u true
  install := install u
  run h := (update h).2

def pairOps (v : Pairs) := Op.write false :: ops v
def add (v : Pairs) := script (pairOps v)

theorem action (v : Pairs) (k : Nat) : (add v).action k=k+dot v := by
  change k+(0+cost (ops v) false)=_
  rw [Nat.zero_add,accumulate]

def debit (u : List Op) (d : Nat) (s : RingScan.Tape) :=
  install u (Rearm.preload (Rearm.carrier 0 (29*d)) s)

/-- The zero read is non-destructive. The subtraction theorem is
partial, with no assertion about borrowing when funds are absent. -/
theorem subtract (h : Machine x n k (debit u d s)) (l : d≤k+cost u true) :
    frame x 1019 (-↑(n+1492:Nat))=decide (0=k) ∧
    Machine (frame x (time u+29*d)) (n+width u) (k+cost u true-d) s := by
  obtain ⟨e,g⟩ := update (u:=u) (s:=Rearm.preload (Rearm.carrier 0 (29*d)) s) h
  have f := g.live
  rw [show 29*(k+cost u true)=29*d+29*(k+cost u true-d) by omega] at f
  have q := e 0 (Nat.zero_le _)
  rw [Nat.mul_zero,Nat.add_zero] at q
  rw [Ruler.add x (time u) (29*d)]
  exact ⟨q,Rearm.common g.space f g.west⟩

theorem arithmetic (v : Pairs) (h : Machine x n k (debit (pairOps v) d s))
    (l : d≤k+dot v) :
    frame x 1019 (-↑(n+1492:Nat))=decide (0=k) ∧
    Machine (frame x (time (pairOps v)+29*d)) (n+width (pairOps v)) (k+dot v-d) s := by
  have e : k+cost (pairOps v) true=k+dot v := action v k
  have y := subtract h (by rw [e];exact l)
  rw [e] at y
  exact y

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
