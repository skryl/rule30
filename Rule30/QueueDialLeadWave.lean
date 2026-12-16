import Rule30.QueueDialLeadStrip

/-! The six starting words all regenerate exactly the same ten-bit 320 after 23 further ticks. -/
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


private theorem checked : ∀t : Fin 23,Tide.Safe (Flare.phase (3+t.val)) (decide ((3+t.val)%2=1))
    (layer t.val) (layer (t.val+1))=true := by decide +kernel

variable {x : Row} {j : Int}

theorem flight (h : Entry x j true) (t : Nat) (l : t≤23) :
    Tide.Holds (run (run x 5) t) (Flare.center (j-6) (3+t))
      (Flare.phase (3+t)) (layer t) := by
  induction t with
  | zero =>
    rw [run,show Flare.center (j-6) (3+0)=j-7 by unfold Flare.center;omega]
    exact starts h
  | succ t ih =>
    have z := Tide.next (ih (by omega)) (checked ⟨t,by omega⟩)
    have d : Flare.center (j-6) (3+t)-Flare.back (decide ((3+t)%2=1))=
        Flare.center (j-6) (3+(t+1)) := by
      unfold Flare.center Flare.back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    have p : Flare.phase (3+t)+39-Flare.back (decide ((3+t)%2=1))=
        Flare.phase (3+(t+1)) := by
      unfold Flare.phase Flare.back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    rw [run,←d,←p]
    exact z

theorem send (h : Entry x j true) : Flare.Cut.PulseAt (run x 28) (j-19) false := by
  have g := flight h 23 (by decide)
  rw [←run_add,show Flare.center (j-6) (3+23)=j-19 by unfold Flare.center;omega] at g
  exact ⟨g.1.phase (by decide),List.mem_singleton.mp g.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
