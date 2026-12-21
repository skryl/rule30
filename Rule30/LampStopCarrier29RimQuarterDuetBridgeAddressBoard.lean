import Rule30.LampStopCarrier29RimQuarterDuetBridgeDial
import Rule30.LampStopCarrier29RimQuarterDuetBridgeWall
import Rule30.LampStopCarrier29RimQuarterDuetZero

/-! A physical board with a literal input word and a lower register
word. The common western setup uses the chosen address and the lower
word. Only the eastern slots vary with the input bits. The move to the
counter preserves the remaining old rounds. -/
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

namespace Adjust.Quarter.Duet.Bridge.Address
open Rearm (Machine)

def slots (K : Nat) (w : List Bool) :=
  copies 16 w ++ List.replicate (16*(K-w.length)) false
def material (p : Route) (u : List Bool) :=
  initial true 0 p u.length (seedTime u)
def board (K : Nat) (p : Route) (u w : List Bool) :=
  Wall.startFrom (16*K) (material p u) (slots K w)
def test (w : List Bool) := decide (0<w.count true)
def output (p : Route) (w : List Bool) := action p (test w)
def time (K : Nat) (p : Route) := Wall.boot (16*K)+momentAt true 0 p
def stage (K : Nat) (p : Route) (u w : List Bool) :=
  frame (board K p u w) (time K p)

variable {K : Nat} {p : Route} {u w : List Bool}

theorem size (h : w.length≤K) : (slots K w).length=16*K+203*0 := by
  rw [slots,List.length_append,Rim.width,List.length_replicate]
  omega

theorem count (K : Nat) (w : List Bool) :
    3416*0+(slots K w).count true=code true (w.count true) := by
  rw [slots,List.count_append,Rim.tally]
  simp [code,List.count_replicate]

theorem launch (p : Route) (u : List Bool) (h : w.length≤K) :
    Machine (frame (board K p u w) (Wall.boot (16*K))) 2
      (code true (w.count true)) (material p u) := by
  have g := Wall.launchFrom (material p u) _ (size h)
  rw [count] at g
  exact g

theorem common (K : Nat) (p : Route) (u w v : List Bool) (i : Int) (l : i≤ -2) :
    board K p u w i=board K p u v i := by
  rw [board,board,Wall.startFrom,Wall.startFrom,if_pos l,if_pos l]

theorem east (p : Route) (u : List Bool) (h : w.length≤K) (i : Int)
    (l : 19+↑(715*(16*K):Nat)≤i) : board K p u w i=Wall.eastern (16*K) i :=
  Wall.rightFrom _ _ (size h) _ (by rw [size h];omega)

theorem results (p : Route) (u : List Bool) (h : w.length≤K) :
    let x := board K p u w
    let f := Wall.boot (16*K)+base true
    Tap.Working (frame x f) 9719 (w.count true) false ∧
    (Sentry.firing (frame x (f+1)) 9719 ↔ w.count true=0) ∧
    frame x (f+8) (-9729)=test w ∧
    live (stage K p u w) (ray 2 p) u.length (seedTime u) (output p w) := by
  have e := execution (p:=p) (j:=0) (readySeed u) (launch p u h) (by omega)
  rw [Ruler.add _ (date true 0) 1,moment,Ruler.add _ (date true 0) 8] at e
  dsimp only
  rw [stage,time,Ruler.add _ _ (momentAt _ _ _),Ruler.add _ _ 8,Ruler.add _ _ 1,
    Ruler.add _ _ (base true)]
  exact ⟨e.1,e.2.1.trans (by omega),e.2.2⟩

theorem installed (p : Route) (u : List Bool) (h : w.length≤K) :
    live (stage K p u w) (ray 2 p) u.length (seedTime u) (output p w) :=
  (results p u h).2.2.2

theorem register (p : Route) (u : List Bool) (h : w.length≤K) :
    let x := stage K p u w
    let n := ray 2 p
    record x n u.length 0=u++[output p w] ∧
    (∀t,∀v : List Bool,v.length=u.length+1 →
      ∃d<2^(u.length+1),record x n u.length (t+d)=v ∧
        ∀j<2^(u.length+1),record x n u.length (t+j)=v → j=d) ∧
    ∀j>u.length,∃k,Rule30.Counter.tap u.length<k ∧
      Clock.Tap (view x n u.length) (2^j) k := by
  have e := installed p u h
  exact ⟨loaded e,e.all (readySeed u),fun _ l => e.higher (readySeed u) l⟩

theorem separated {v : List Bool} (h : w.length≤K) (g : v.length≤K)
    (l : output p v=(!output p w)) (u : List Bool) (t : Nat) :
    let m := time K p
    let n := ray 2 p
    let i := (↑m:Int)-↑n-↑t
    run (board K p u v) (m+t) i=(!run (board K p u w) (m+t) i) ∧
    ∀j<i,run (board K p u v) (m+t) j=run (board K p u w) (m+t) j := by
  have a := installed p u h
  have c := installed p u g
  rw [l] at c
  have f := opposite a c (readySeed _) t
  have z (d : List Bool) (j : Int) :
      Carrier.ray (view (stage K p u d) (ray 2 p) u.length) t j=
      run (board K p u d) (time K p+t)
        (j-↑(ray 2 p+Rule30.Counter.tap u.length:Nat)+↑(time K p)-↑t) := by
    have e : view (stage K p u d) (ray 2 p) u.length=
        Sensor.translate (run (board K p u d) (time K p))
          (↑(time K p)-↑(ray 2 p+Rule30.Counter.tap u.length:Nat)) := by
      funext i
      rw [view,stage,Ruler.frame,Sensor.translate]
      congr 1
      omega
    rw [Carrier.ray,e,Sensor.move,←run_add]
    congr 1
    omega
  dsimp only
  constructor
  · rw [z,z,show (↑(Rule30.Counter.tap u.length):Int)-↑(ray 2 p+Rule30.Counter.tap u.length:Nat)+
        ↑(time K p)-↑t=↑(time K p)-↑(ray 2 p)-↑t by omega] at f
    exact f
  intro j e
  let k := j+↑(ray 2 p+Rule30.Counter.tap u.length:Nat)-↑(time K p)+↑t
  have u' : k≤↑(Rule30.Counter.tap u.length)-1 := by unfold k;omega
  have q := (c.lower (readySeed u) t k u').trans (a.lower (readySeed u) t k u').symm
  rw [z,z,show k-↑(ray 2 p+Rule30.Counter.tap u.length:Nat)+↑(time K p)-↑t=j by
    unfold k;omega] at q
  exact q

end Adjust.Quarter.Duet.Bridge.Address
end Rule30.LampStop.Carrier29.Rim
