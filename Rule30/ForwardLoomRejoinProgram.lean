import Rule30.ForwardLoomRejoinPath

/-! Two 145-bit masks encode the common 290-tick continuation.
The last 34 ticks return the stored value to the writer's phase. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

def mask := 0x1530f363ddc19955fa15a2e182059c6bd9f8a
def side := 0x114f10000204030008002081123820038040

def program : Plan :=
  List.ofFn fun i : Fin 145 => (mask.testBit i.val,side.testBit i.val)

theorem count : program.length=145 := List.length_ofFn

def lead (b : Bool) := Recall.data 5 25 b
def archive (b : Bool) := Recall.readKey 5 25 208 b
def chosen (b flip : Bool) := if flip then Recall.toggle (archive b) 84 else archive b
def exit (b flip : Bool) := sweep program (chosen b flip)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem admits (b flip : Bool) : fits program (chosen b flip)=true := by
  cases b <;> cases flip <;> decide +kernel

theorem low (b flip : Bool) : exit b flip%8192=if b ^^ flip then 3690 else 1188 := by
  cases b <;> cases flip <;> decide +kernel

theorem phase (b flip : Bool) : Holds (exit b flip) (!(!(b ^^ flip))) := by
  rw [Holds,inside,low]
  cases b <;> cases flip <;> decide +kernel

end Rule30.ForwardLoom.Rejoin
