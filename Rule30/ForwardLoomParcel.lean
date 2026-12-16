import Rule30.ForwardLoomHarvestFamily

/-! One temporal input bit controls an ordinary packet. The
script after that bit is independent of it on every input. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

def beginAt := Cycle.pairs [true,false,true,true,true,false,true,false]
def before := Cycle.pairs [false,true,false,true,true,true,false,true,true,true,false,true,true]
def after := Cycle.pairs [true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,false]
def front := beginAt++before
def branch (b : Bool) := [b,true]++Parcel.after
def write (b : Bool) := front++branch b

def align (o : Bool) := if o then
  Cycle.pairs [false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false]++hold++hold++hold
  else Cycle.pairs [false,true,true,true,false,true,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true,false,false]++hold++hold

def initial := 1130
def transfer (b o : Bool) := write b++align o
def script (b : Bool) (w : Word) := transfer b (Harvest.orientation w)++Harvest.text w
def input (b : Bool) (w : Word) := Harvest.lane (script b w) Parcel.initial

def ahead := Watched.Control.Store.feed front Parcel.initial
def data (b : Bool) := Watched.Control.Store.feed (branch b) ahead
def selected (b flip : Bool) := if flip then Recall.toggle (data b) 2 else data b
def register (b flip o : Bool) := Watched.Control.Store.feed (align o) (selected b flip)

theorem sizeWrite (b : Bool) : (write b).length=76 := rfl

theorem sizeAlign (o : Bool) : (align o).length=86 := by cases o <;> rfl

theorem sizeTransfer (b o : Bool) : (transfer b o).length=162 := by cases o <;> rfl

theorem sizeScript (b : Bool) (w : Word) :
    (script b w).length=54*(w.length+5) := by
  rw [script,List.length_append,sizeTransfer,Harvest.length]
  omega

end Rule30.ForwardLoom.Parcel
