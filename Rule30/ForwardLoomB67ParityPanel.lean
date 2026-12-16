import Rule30.ForwardLoomB67ParityPhase
import Rule30.DoubleRelayBobbinTrackShape

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

open Quad.Glider.Courier
open Rotor.Front.Pair.Compass.Queue
open Cable
open Bobbin.Dispatch (Timed setup tempo start onTime read tap writing evaluate xorWith reports splice)

def header (P : Word) := (Shape.appendants P).flatten

theorem length (P : Word) : (header P).length=8*P.length+56 := by
  rw [header,List.length_flatten,Shape.total]

variable (P : Word)

def panel (q : Bool) (ops : List Op) : Row :=
  let j := start ops.length
  fun i => if i<j then setup (tempo ops.length) j ops i
    else if i<j+46 then (Quad.Glider.Courier.mark q).testBit (i-j).toNat
    else ((header P)[(i-j-46).toNat]?).getD false

theorem timed (q : Bool) (ops : List Op) :
    Timed (panel P q ops) (tempo ops.length) 0 (start ops.length) q ops := by
  apply onTime
  constructor
  · intro i h
    dsimp only [panel]
    rw [if_neg (by omega),if_pos (by omega),show
      (start ops.length+↑i-start ops.length).toNat=i by omega]
  intro i h
  dsimp only [panel]
  rw [if_pos h]

theorem east (q : Bool) (ops : List Op) (i : Nat) :
    panel P q ops (start ops.length+46+↑i)=((header P)[i]?).getD false := by
  dsimp only [panel]
  rw [if_neg (by omega),if_neg (by omega),
    show (start ops.length+46+↑i-start ops.length-46).toNat=i by omega]

theorem blank (q : Bool) (ops : List Op) (i : Int)
    (h : start ops.length+46+↑(8*P.length+56:Nat)≤i) : panel P q ops i=false := by
  dsimp only [panel]
  rw [if_neg (by omega),if_neg (by omega),
    List.getElem?_eq_none (by rw [length];omega)]
  rfl

theorem stock (q : Bool) (ops : List Op) (i : Int) (h : i<142+72*↑(tempo ops.length)) :
    panel P q ops i=Flare.bit (47+(i-Flare.site 0)) :=
  (timed P q ops).correct.1.west i h

theorem atPrefix (q : Bool) (pre ops : List Op) :
    Timed (panel P q (pre++ops)) (tempo (pre++ops).length) (33*pre.length)
      (endpoint (start (pre++ops).length) pre.length) (result q pre) ops := by
  have a := Timed.follow pre (timed P q (pre++ops))
  rwa [Nat.zero_add] at a

theorem carried (q : Bool) (pre ops : List Op) :
    read (panel P q (pre++ops)) (pre++ops).length pre.length=result q pre := by
  have h := (atPrefix P q pre ops).ready.marker.bit
  rw [Ruler.frame] at h
  rw [Bobbin.Dispatch.read,←h,show tap (pre++ops).length pre.length=
    endpoint (start (pre++ops).length) pre.length+45+↑(33*pre.length:Nat)
      by unfold tap endpoint;omega]

theorem gates (q : Bool) (pre : List Op) (g : Op) (gs : List Op) :
    let u := pre++g::gs
    let x := panel P q u
    let k := pre.length
    let p := writing u.length k
    let y := run x (33*k+32)
    run x (33*k+31) (p-1)=g.data ∧ y (p-2)=g.bias ∧ y (p-1)=g.block ∧
      y p=(g.data ^^ read x u.length k) ∧
      read x u.length (k+1)=(y (p-2) ^^ (y (p-1) || y p)) := by
  have h := (atPrefix P q pre (g::gs)).ready
  obtain ⟨_,a,b,c,d,e⟩ := h.head.gate h.marker
  rw [←Ruler.add,Ruler.frame] at a b c d e
  dsimp only
  rw [carried P]
  let u := pre++g::gs
  let j := endpoint (start u.length) pre.length
  let k := pre.length
  have l : writing u.length k=j-1+↑(33*k+32:Nat) := by unfold writing j k endpoint;omega
  rw [l,show j-1+↑(33*k+32:Nat)-1=j-1+↑(33*k+31:Nat) by omega,a,
    show j-1+↑(33*k+32:Nat)-2=j-3+↑(33*k+32:Nat) by omega,b,
    show j-1+↑(33*k+31:Nat)=j-2+↑(33*k+32:Nat) by omega,c,d]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rw [Bobbin.Dispatch.read,show 33*(k+1)=33*k+33 by omega,
    show tap u.length (k+1)=j-3+↑(33*k+33:Nat) by unfold tap j endpoint k;omega]
  exact e



end Rule30.ForwardLoom.B67.Parity
