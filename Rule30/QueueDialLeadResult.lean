import Rule30.QueueDialLeadDecision

/-! A width-linear equality circuit can be placed after any chosen number of 143-tick delays, directly to the west of a genuine moving program and its literal tape. -/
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


def station (u : Pairs) (n h : Nat) := 4*u.length+1+143*n+h

theorem guard (u : Pairs) (n h : Nat) (i : Int) (g : i<9+34*↑(143*n:Nat)) :
    mask u (station u n h) i=Flare.bit (38+i) := by
  have w : Armed (mask u (station u n h)) u (station u n h) := fun _ _ => rfl
  rw [west w i (by unfold station pin cost;omega)]
  exact Flare.same (by unfold pin cost;omega)

def layout (p : CTS.Program) (w : Word) (u : Pairs) (n h : Nat) : Layout where
  p := p
  w := w
  d := boundary u (station u n h)
  n := n
  mask := mask u (station u n h)
  room := by unfold boundary edge pin station;omega
  low := guard u n h

variable (p : CTS.Program) (w : Word) (u : Pairs) (n h : Nat)

theorem ready : Armed (layout p w u n h).stage u (station u n h) :=
  fun z l => (layout p w u n h).stageEq z l

theorem routed :
    let k := station u n h
    let q := layout p w u n h
    let t := 143*n+cost u
    let test := q.join (changed q.stage u k)
    run q.board t (pin k)=QueueVeto.Compare.same u ∧
    (QueueVeto.Compare.same u=true →
      Hit (trace q.board 2) (t+due k) ∧ Quiet test ∧
      Flare.Cut.PulseAt (run q.board (t+28)) (anchor k) false) ∧
    (QueueVeto.Compare.same u=false →
      Quiet (trace q.board 2) ∧ Hit test (t+due k) ∧
      ∀s z,z<pin k-9 → run q.board (t+5+s) z=Flare.bit (38+z+39*↑(t+5+s:Nat))) := by
  intro k q t test
  have a : Armed q.stage u k := ready p w u n h
  obtain ⟨z,f,g⟩ := decision a (by unfold k station;omega)
  refine ⟨by unfold t;rw [run_add];exact z,?_,?_⟩
  · intro r
    obtain ⟨c,d,b⟩ := f r
    unfold t
    rw [Nat.add_assoc,Nat.add_assoc (143*n) _ 28,run_add]
    exact ⟨q.shiftHit c,q.joinQuiet d,b⟩
  intro r
  obtain ⟨c,d,b⟩ := g r
  unfold t
  rw [Nat.add_assoc]
  refine ⟨q.shiftQuiet c,q.joinHit d,?_⟩
  intro s z l
  rw [Nat.add_assoc (143*n) _ 5,Nat.add_assoc (143*n) _ s,run_add]
  exact (b s z l).trans (Flare.same (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
