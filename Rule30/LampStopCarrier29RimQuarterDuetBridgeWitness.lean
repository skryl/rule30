import Rule30.LampStopCarrier29RimQuarterDuetBridgeWall
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWatch
import Rule30.LampStopCarrier29RimQuarterDuetZero

/-! A finite literal word controls the first hit of a moving detector on
fixed exteriors. One unchanged supply drives all the later banks. Only
the input slots depend on the word. -/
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
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Witness
open Rearm (Machine)
def blocks (n : Nat) := 2*(8*(n/7)+2)
def limit (n : Nat) := 203*blocks n
def initial (w : List Bool) :=
  copies 128 w ++ List.replicate (limit w.length-128*w.length) false
def index (w : List Bool) := 427*(w.length/7)+106+w.count true
def board (a : Bank) (w : List Bool) := Wall.startFrom 0 (supply true a) (initial w)
def date (w : List Bool) := Sentry.date (Tap.trial (index w))

theorem length (w : List Bool) : (initial w).length=0+203*blocks w.length := by
  rw [initial,List.length_append,Rim.width,List.length_replicate]
  unfold limit blocks
  omega

theorem tally (w : List Bool) :
    3416*blocks w.length+(initial w).count true=code true (Tap.trial (index w)) := by
  rw [initial,List.count_append,Rim.tally]
  simp [blocks,code,Tap.trial,index,List.count_replicate]
  omega

theorem clock (w : List Bool) :
    date w=403185+1585024*(w.length/7)+3712*w.count true := by
  unfold date Sentry.date Tap.trial index
  omega

theorem launched (a : Bank) (w : List Bool) :
    Machine (frame (board a w) 6) 2 (code true (Tap.trial (index w))) (supply true a) := by
  have g := Wall.launchFrom (supply true a) _ (length w)
  rw [tally] at g
  exact g

theorem shared (a : Bank) (u v : List Bool) (i : Int) (l : i≤ -2) :
    board a u i=board a v i := by
  rw [board,board,Wall.startFrom,Wall.startFrom,if_pos l,if_pos l]

theorem backgrounds (a : Bank) :
    ∃l : Int,∃p : Nat,0<p ∧ ∀w,
      (∀i≤l,board a w i=board a [] i ∧ board a w (i-p)=board a w i) ∧
      ∀i : Int,19+↑(715*(initial w).length:Nat)≤i → board a w i=Wall.eastern 0 i := by
  have g := (preserve (a:=a) (s:=stock a) (launched a [])).2.2
  rw [←Ruler.add] at g
  obtain ⟨b,p,pos,_,z⟩ := tail g
  refine ⟨-↑(2+span a+span a:Nat)-↑b,p,pos,fun w => ⟨?_,?_⟩⟩
  · intro i l
    exact ⟨shared _ _ _ _ (by omega),(shared a w [] (i-p) (by omega)).trans
      ((z i l).trans (shared a [] w i (by omega)))⟩
  exact Wall.rightFrom _ _ (length w)

/-- From tick zero, the first hit depends on the computed tally. At the
same old register, the high bit then initiates two increments. -/
theorem found (a : Bank) (w : List Bool) :
    let x := board a w
    let t := date w
    Sentry.First x 9719 t ∧
    frame x (t+7) (-9729)=false ∧
    Tap.rest (frame x (t+8)) 9719=1 ∧
    Tap.rest (frame x (t+8)) 9721=Tap.input (index w) ∧
    Tap.rest (frame x (t+9)) 9721=(Tap.input (index w)+1)%4 :=
  Sentry.consumed (a:=a) (s:=stock a) (launched a w)

/-- The same initial row also runs the moving assignment loop. -/
theorem independent (a : Bank) (w : List Bool) (j : Nat) :
    let x := frame (board a w) 6
    Machine (rowAt x true a j) (rayAt 2 a j)
      (code (phase true j) (value a (Tap.trial (index w)) j)) (supply (phase true j) a) :=
  onward (launched a w) j

end Witness
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
