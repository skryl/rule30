import Rule30.QueueDialLeadClock

/-! An arbitrary sequence of literal bit pairs feeds the port. All positions above the comparison circuit remain free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000


open CyclicScan
open Packet (Has)
open QueueVeto.Compare (Pairs)


def cost (u : Pairs) := 33*u.length
def edge (u : Pairs) (k : Nat) : Int := pin k+29*↑u.length
def boundary (u : Pairs) (k : Nat) := edge u k+1
def mask (u : Pairs) (k : Nat) : Row := fun i =>
  if i<edge u k then QueueVeto.Compare.prepare (edge u k) u (port (pin k)) i else true

def Armed (x : Row) (u : Pairs) (k : Nat) :=
  ∀i<boundary u k,x i=mask u k i

variable {x : Row} {u : Pairs} {k : Nat}

theorem pins (h : Armed x u k) :
    Vote.Ready x (edge u k) (QueueVeto.Compare.prepare (edge u k) u (port (pin k))) true := by
  have e : port (pin k) (edge u k-29*↑u.length-1)=false := by
    rw [edge,Int.add_sub_cancel,endLow]
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [h _ (by unfold boundary;omega),mask,if_pos (by omega)]
  · rw [h _ (by unfold boundary;omega),mask,if_pos (by omega)]
    exact QueueVeto.Compare.prepare.reserve _ _ _ e
  rw [h _ (by unfold boundary;omega),mask,if_neg (by omega)]

theorem result (h : Armed x u k) :
    Entry (run x (cost u)) (pin k) (QueueVeto.Compare.same u) := by
  have a := QueueVeto.Compare.through (pins h) (by rw [edge,Int.add_sub_cancel,endLow])
  rw [Bool.true_and,edge,Int.add_sub_cancel] at a
  exact accept a

theorem west (h : Armed x u k) :
    Base x (pin k-169-32*↑(cost u)) (18-71*5-71*↑(cost u)) :=
  Flare.Back.past (away (result h))

theorem space (h : 4*u.length+1≤k) : 9+2*↑(cost u)<pin k-169-32*↑(cost u) := by
  unfold pin cost;omega

theorem initialField (h : Armed x u k) (g : 4*u.length+1≤k) (t : Nat) (l : t<cost u) :
    trace x 2 t=Flare.Mill.Socket.clock t := by
  have f := space g
  rw [trace,(west h).below t 2 (by omega),Flare.Mill.Socket.clock]
  exact Flare.same (by unfold cost pin;omega)

theorem returns (h : Armed x u k) (g : 4*u.length+1≤k) :
    trace x 2=splice Flare.Mill.Socket.clock (clocked (run x (cost u))) (cost u) := by
  funext t
  rw [splice]
  split
  · exact initialField h g _ (by omega)
  rw [clocked,trace,trace,←run_add,Nat.add_sub_of_le (by omega)]

def after (x : Row) (u : Pairs) (k : Nat) :=
  Flare.Copy.flip (run x (cost u)) (pin k)
def changed (x : Row) (u : Pairs) (k : Nat) :=
  splice (trace x 2) (clocked (after x u k)) (cost u)

theorem edit (h : Armed x u k) (g : 4*u.length+1≤k) :
    changed x u k=splice Flare.Mill.Socket.clock (clocked (after x u k)) (cost u) := by
  funext t
  unfold changed splice
  split
  · exact initialField h g _ (by omega)
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
