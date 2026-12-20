import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomFixed

/-!
Two stored bits on a uniform fourteen-tick command interface.
The six cells beyond the starting register are free. They need
neither a timing mark nor a copy of either bit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 7300
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3200000

structure Reg where
  lo : Bool
  hi : Bool
  deriving DecidableEq, Repr

structure Cmd where
  arithmetic : Bool
  invert : Bool
  retain : Bool
  deriving DecidableEq, Repr

def value (r : Reg) := r.lo.toNat+2*r.hi.toNat
def action (a : Cmd) (r : Reg) : Reg :=
  ⟨(a.arithmetic && r.lo) ^^ a.invert,
    if a.arithmetic then
      if a.retain then (r.hi ^^ !r.lo) else (!r.hi && !r.lo)
    else (a.retain && r.hi && !r.lo)⟩

def dec : Cmd := ⟨true,true,true⟩
def borrow : Cmd := ⟨true,false,true⟩
def zeroTest : Cmd := ⟨true,false,false⟩
def set (v : Bool) : Cmd := ⟨false,v,false⟩
def clear (v : Bool) : Cmd := ⟨false,v,true⟩

def pulses (a : Cmd) := Register.pulses (match a.arithmetic,a.invert,a.retain with
  | false,false,false => "33321202320030"
  | false,false,true  => "33321303222030"
  | false,true,false  => "33321202310300"
  | false,true,true   => "33321303203000"
  | true,false,false  => "33311130010300"
  | true,false,true   => "33313010332030"
  | true,true,false   => "33311130032030"
  | true,true,true    => "33313010310300")

abbrev Panel := State × State
def carry (r : State) := pair r.2
def march (u : Panel) (p : Op) := (tick u.1 p,tick u.2 (carry u.1))
def low (l : Bool) := entry false l
def high (l h : Bool) : State := ((false,l,true,true),true,true,false,h)
def packed (r : Reg) : Panel := (low r.lo,high r.lo r.hi)
def pad (r : Reg) (a b c d e f : Bool) : Panel :=
  (((false,r.lo,false,r.lo),true,true,true,true),
    (false,r.hi,a,b),c,d,e,f)

theorem length (a : Cmd) : (pulses a).length=14 := by
  obtain ⟨i,j,k⟩ := a
  cases i <;> cases j <;> cases k <;> rfl

theorem semantics (r : Reg) :
    value (action dec r)=(value r+3)%4 ∧
    (action borrow r)=⟨r.lo,r.hi ^^ !r.lo⟩ ∧
    (action zeroTest r).hi=decide (value r=0) ∧
    (action (clear false) r)=⟨false,r.hi && !r.lo⟩ := by
  obtain ⟨l,h⟩ := r
  revert l h
  decide +kernel

def Valid (u : Cmd) := ∀l h a b c d e f,
  (pulses u).foldl march (pad ⟨l,h⟩ a b c d e f)=packed (action u ⟨l,h⟩)

theorem checkDec : Valid dec := by intro l;cases l <;> decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
