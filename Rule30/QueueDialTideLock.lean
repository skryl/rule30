import Rule30.QueueDialTideRead

/-! A single physical high in the periodic field is an enable. Clearing it enters a permanent shield after one tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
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


open Flare.Mill (slide slideRun)

private def testBit (i : Int) := if i=9 then !Flare.bit (25+i) else Flare.bit (25+i)

private theorem prepared {x : Row} (h : Base x 16 41) (i : Int) (l : i<16) :
    Flare.Copy.flip x 9 i=testBit i := by
  rw [Flare.Copy.flip,h i l,testBit,show 41+(i-16)=25+i by omega]

theorem lock {x : Row} (h : Base x 16 41) : Flare.Cut.Locked (run (Flare.Copy.flip x 9) 1) 5 := by
  have w : ∀i : Fin 9, (154:Nat).testBit i.val=localRule (testBit (6+↑i.val-1))
      (testBit (6+↑i.val)) (testBit (6+↑i.val+1)) := by decide +kernel
  have g : Packet.Has (run (Flare.Copy.flip x 9) 1) 6 9 154 := by
    intro i l
    rw [run,run,Rule30.step,prepared h _ (by omega),prepared h _ (by omega),
      prepared h _ (by omega)]
    exact w ⟨i,l⟩
  constructor
  · intro i l
    rw [run,run,Rule30.step,Flare.Copy.flip,if_neg (by omega),Flare.Copy.flip,
      if_neg (by omega),Flare.Copy.flip,if_neg (by omega),
      h _ (by omega),h _ (by omega),h _ (by omega)]
    rw [show 41+(i-1-16)=41+(i-16)-1 by omega,show 41+(i+1-16)=41+(i-16)+1 by omega,
      Flare.tick]
    exact Flare.same (by omega)
  rw [Flare.Cut.packedWord g]
  decide +kernel

theorem change {x : Row} {z : Int} (h : Base x (z+7) 41) (g : 20<z) (t : Nat) :
    run (Flare.Copy.flip x z) t 2=Flare.bit (34+(2-z)+39*↑t) := by
  cases t with
  | zero =>
    rw [run,Flare.Copy.flip,if_neg (by omega),h _ (by omega)]
    exact Flare.same (by omega)
  | succ t =>
    have y : Base (Flare.Mill.slide x (z-9)) 16 41 := by
      intro i l
      rw [slide,h _ (by omega)]
      exact Flare.same (by omega)
    have s : Flare.Copy.flip (Flare.Mill.slide x (z-9)) 9=
        Flare.Mill.slide (Flare.Copy.flip x z) (z-9) := by
      funext i
      simp only [Flare.Copy.flip,Flare.Mill.slide,show i+(z-9)=z ↔ i=9 by omega]
    have c := (lock y).keep (by decide) t
    have a := c.1 (2-(z-9)) (by omega)
    rw [s,←run_add,Flare.Mill.slideRun,Flare.Mill.slide,Int.sub_add_cancel,Nat.add_comm] at a
    rw [a]
    exact Flare.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
