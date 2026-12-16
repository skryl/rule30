import Rule30.QueueDialSurgeRead

/-! On one of the 78 relative positions the very same carrier crossing is also a loss point. No assumption on the attainable distribution of ranks is made. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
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

open Tide (Shape Holds Safe next command rank tap gap ray origin)
open Packet (Has evolve agree)

open Flare.Mill (slide slideRun slideWord)
open Flare.Cut (PulseAt)

theorem reset {x : Row} {a : Int} (h : PulseAt x a true) (l : 10≤a) (t : Nat) :
    run (Flare.Copy.flip (run x 4) (a-1)) t 2=Flare.bit (40-(a-9)+39*(4+↑t)) := by
  have v : PulseAt (slide x (a-9)) 9 true := by
    rw [Flare.Cut.PulseAt,slideWord,show 9+(a-9)=a by omega]
    refine ⟨?_,h.2⟩
    intro i g
    rw [slide,h.1 _ (by omega)]
    exact Flare.same (by omega)
  have p : Flare.Cut.cut (slide x (a-9)) true=
      slide (Flare.Copy.flip (run x 4) (a-1)) (a-9) := by
    rw [Flare.Cut.cut,show Flare.Cut.lag true=4 by decide,show Flare.Cut.pin true=8 by decide,slideRun]
    funext i
    simp only [Flare.Copy.flip,slide,show i+(a-9)=a-1 ↔ i=8 by omega]
  rw [←show run (slide (Flare.Copy.flip (run x 4) (a-1)) (a-9)) t (2-(a-9))=
      run (Flare.Copy.flip (run x 4) (a-1)) t 2 from by rw [slideRun,slide,Int.sub_add_cancel],←p]
  cases t with
  | zero =>
    rw [run,Flare.Cut.west (Flare.Cut.contact v) true _ (by rw [show Flare.Cut.pin true=8 by decide];omega)]
    exact Flare.same (by rw [show Flare.Cut.pin true=8 by decide,show Flare.Cut.lag true=4 by decide];omega)
  | succ t =>
    have y := (Flare.Cut.lock v).keep (by decide) t
    have k := y.1 (2-(a-9)) (by omega)
    rw [show Flare.Cut.delay true=1 by decide,show Flare.Cut.phaseAt true=2 by decide,←run_add] at k
    rw [Nat.add_comm] at k
    rw [k]
    exact Flare.same (by omega)

theorem localLoss {x : Row} {a : Int} (h : PulseAt x a false) (m : Nat)
    (f : 156≤m) (l : m%78=44) (b : 65≤a-↑m+↑(cross m)) (t : Nat) :
    run (Flare.Copy.flip (run x (cross m)) (a-↑m+↑(cross m))) t 2=
      Flare.bit (40-(a-9)+39*(↑(cross m)+↑t)) := by
  let j := 2*(m/78)+1
  have u : cross m=26*j+4 := by
    have v : time (m%78)=82 := by rw [l];decide +kernel
    unfold cross j
    omega
  have g : a-↑m+↑(cross m)=a-13*↑j-1 := by unfold j at *;omega
  have z := h.flight j
  rw [decide_eq_true (by unfold j;omega : j%2=1),Bool.false_xor] at z
  rw [g,u,run_add,reset z (by omega)]
  exact Flare.same (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
