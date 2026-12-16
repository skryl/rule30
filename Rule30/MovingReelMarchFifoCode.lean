import Rule30.MovingReelMarchFifo

/-!
Two independent literal inputs on neighboring cells. Two passes
load a stored pair. The first pass of every update emits its head
at offset 12 and clears all twelve lower cells.
-/
namespace Rule30.MovingReel.March.Fifo
open Drive (Command Program)
open Cache (At keep)
open Center.Reverse (word)

def source (a b : Bool) := 0x94577+4096*a.toNat+2048*b.toNat

def middle (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0xef98f7
  | false,true => 0xff98f7
  | true,false => 0xbd98f7
  | true,true => 0xd8d8f7

def pair (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x4f98f7
  | false,true => 0xaf98f7
  | true,false => 0xf7d8f7
  | true,true => 0x1598f7

def front (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0xef2000
  | false,true => 0xa72000
  | true,false => 0xa0d000
  | true,true => 0x817000

def first : Command := ⟨0x3ee21c0,0x1b9,0x19c3f⟩

def startCut (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x12a6a33
  | false,true => 0x3e404e7
  | true,false => 0x22be0b3
  | true,true => 0x163f861

def loadCut (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x2d6cd0a
  | false,true => 0x16d0c5e
  | true,false => 0x755418
  | true,true => 0x151ff01

def waitCut (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x16d07c5
  | false,true => 0x2d6cda0
  | true,false => 0x151ff08
  | true,true => 0x23f006f

def firstCut (a b : Bool) : Nat :=
  match a,b with
  | false,false => 0x35507c5
  | false,true => 0x32561e3
  | true,false => 0x3e400bf
  | true,true => 0xf8096f

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

theorem startOK (a b : Bool) :
    Good keep (source a b) (middle a b) (startCut a b) := by
  cases a <;> cases b <;> decide +kernel

theorem loadOK (a b : Bool) :
    Good keep (middle a b) (pair a b) (loadCut a b) := by
  cases a <;> cases b <;> decide +kernel

theorem waitOK (a b : Bool) :
    Good keep (pair a b) (pair a (!b)) (waitCut a b) := by
  cases a <;> cases b <;> decide +kernel

theorem firstOK (a b : Bool) :
    Good first (pair a b) (front a b) (firstCut a b) := by
  cases a <;> cases b <;> decide +kernel

variable {p : Program} {z : Row} {a b : Bool} {i : Nat}

theorem loadPair (h : At p z i 24 (source a b)) (e : p i=some keep) (f : p (i+1)=some keep) :
    At p z (i+2) 24 (pair a b) :=
  applyStep (applyStep h e (startOK ..)) f (loadOK ..)

theorem waitPair (h : At p z i 24 (pair a b)) (e : p i=some keep) (f : p (i+1)=some keep) :
    At p z (i+2) 24 (pair a b) := by
  have g := applyStep (applyStep h e (waitOK ..)) f (waitOK ..)
  rw [Bool.not_not] at g
  exact g

theorem hidden (h : At p z i 24 (pair a b)) : word (station z i) 0 14=0x18f7 := by
  rw [←cropped _ _ 14 24 (by decide),h.data]
  cases a <;> cases b <;> decide +kernel

theorem exposed (h : At p z i 24 (front a b)) :
    word (station z i) 0 12=0 ∧ run z (26*i) (position i+12)=a := by
  have f := h.pin (by decide : 12<24)
  rw [show (↑(12:Nat):Int)=12 by decide] at f
  rw [←cropped _ _ 12 24 (by decide),h.data,f]
  cases a <;> cases b <;> decide +kernel

end Rule30.MovingReel.March.Fifo
