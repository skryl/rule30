import Rule30.ForwardLoomBobbinDispatchBoard

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! The q bit at every 33-tick return selects the append by
an actual high command of the five-rule source. -/
def tap (n k : Nat) := start n+45-15*↑k
def read (x : Row) (n k : Nat) := run x (33*k) (tap n k)
def writing (n k : Nat) := start n+31-15*↑k

theorem atPrefix (q : Bool) (pre ops : List Op) :
    Timed (board q (pre++ops)) (tempo (pre++ops).length) (33*pre.length)
      (endpoint (start (pre++ops).length) pre.length) (result q pre) ops := by
  have a := Timed.follow pre (timed q (pre++ops))
  rwa [Nat.zero_add] at a

theorem carried (q : Bool) (pre ops : List Op) :
    read (board q (pre++ops)) (pre++ops).length pre.length=result q pre := by
  have h := (atPrefix q pre ops).ready.marker.bit
  rw [frame] at h
  rw [read,←h,show tap (pre++ops).length pre.length=
    endpoint (start (pre++ops).length) pre.length+45+↑(33*pre.length:Nat)
      by unfold tap endpoint;omega]

theorem commands (q : Bool) (pre ops : List Op) :
    let u := pre++ops
    let y := read (board q u) u.length pre.length
    let w := tape q u
    let t := date q u pre.length
    Fifo.phase t=Fifo.Exact.phaseOf y ∧
      ∃ys,line source w t=true::ys ∧ line source w (t+1)=ys++Fifo.Exact.mark y := by
  dsimp only
  rw [carried]
  exact generated q pre ops

theorem gates (q : Bool) (pre : List Op) (g : Op) (gs : List Op) :
    let u := pre++g::gs
    let x := board q u
    let k := pre.length
    let p := writing u.length k
    let y := run x (33*k+32)
    run x (33*k+31) (p-1)=g.data ∧ y (p-2)=g.bias ∧ y (p-1)=g.block ∧
      y p=(g.data ^^ read x u.length k) ∧
      read x u.length (k+1)=(y (p-2) ^^ (y (p-1) || y p)) := by
  have h := (atPrefix q pre (g::gs)).ready
  obtain ⟨_,a,b,c,d,e⟩ := h.head.gate h.marker
  rw [←Ruler.add,frame] at a b c d e
  dsimp only
  rw [carried]
  let u := pre++g::gs
  let j := endpoint (start u.length) pre.length
  let k := pre.length
  have l : writing u.length k=j-1+↑(33*k+32:Nat) := by unfold writing j k endpoint;omega
  rw [l,show j-1+↑(33*k+32:Nat)-1=j-1+↑(33*k+31:Nat) by omega,a,
    show j-1+↑(33*k+32:Nat)-2=j-3+↑(33*k+32:Nat) by omega,b,
    show j-1+↑(33*k+31:Nat)=j-2+↑(33*k+32:Nat) by omega,c,d]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rw [read,show 33*(k+1)=33*k+33 by omega,
    show tap u.length (k+1)=j-3+↑(33*k+33:Nat) by unfold tap j endpoint k;omega]
  exact e

end Rule30.ForwardLoom.Bobbin.Dispatch
