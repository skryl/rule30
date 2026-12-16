import Rule30.QueueDialLeadPort

/-! A pair of finite certificates for the two branch profiles at tick five. The upper seven bits are unconstrained. -/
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


def packed (b : Bool) (v : Nat) := Plan.Packed.join 1 4 0 (output b v)

theorem packet {x : Row} {j : Int} {e : Bool} (h : Entry x j e) :
    ∃u : Fin 128,Has (run x 5) (j-9) 12 (packed e u.val) := by
  have w : Has (run x 5) (j-9) 4 0 := by
    intro i l
    rw [lower h _ (by omega),if_neg (by omega),Nat.zero_testBit]
  obtain ⟨u,f⟩ := gate h
  rw [show j-5=j-9+↑(4:Nat) by omega] at f
  exact ⟨u,w.append f⟩

def fronts : List (List Nat) := [
  [24, 152, 280, 536, 664, 920],
  [88, 472, 600, 856, 984],
  [77, 205, 333, 589, 717, 973],
  [232, 488, 744, 1000],
  [45, 301, 557, 813],
  [201, 713, 969],
  [126, 382, 638, 894],
  [262, 518, 774],
  [394, 778, 906],
  [438, 822],
  [146, 466, 658],
  [189, 509, 1021],
  [5, 389, 517, 901],
  [24, 408, 536],
  [44, 236, 556, 748, 812],
  [79, 207, 591, 719, 975],
  [113, 241, 369, 625, 753, 881, 1009],
  [52, 308, 564, 820],
  [86, 470, 598, 854, 982],
  [167, 423, 679, 935],
  [184, 440, 696, 952],
  [281, 793],
  [431, 943],
  [320]]

def layer (t : Nat) : Tide.Shape := ⟨10,fronts.getD t []⟩

set_option maxHeartbeats 4000000 in
private theorem proof : ∀i : Fin 128,
    (Flare.shield 0).testBit (packed false i.val%512)=true ∧
    (layer 0).values.contains ((packed true i.val >>> 2)%1024)=true := by decide +kernel

variable {x : Row} {j : Int}

theorem shielded (h : Entry x j false) :
    Flare.Band (run x 5) (j-9) 18 9 (Flare.shield 0) := by
  obtain ⟨u,f⟩ := packet h
  refine ⟨field h,?_⟩
  rw [Flare.Cut.chip f (r:=0) (by omega) (by decide),Nat.shiftRight_zero]
  exact (proof u).1

theorem hold (h : Entry x j false) (t : Nat) (z : Int) (l : z<j-9) :
    run x (5+t) z=Flare.bit (18+(z-(j-9))+39*↑t) := by
  have a : Flare.Cut.Locked (Flare.Mill.slide (run x 5) (j-15)) 0 := by
    have f := shielded h
    constructor
    · intro i g
      rw [Flare.Mill.slide,f.1 _ (by omega)]
      exact Flare.same (by omega)
    rw [Flare.Mill.slideWord,show 6+(j-15)=j-9 by omega]
    exact f.2
  have y := (a.keep (by decide) t).1 (z-(j-15)) (by omega)
  rw [Flare.Mill.slideRun,←run_add,Flare.Mill.slide,Int.sub_add_cancel] at y
  rw [y]
  exact Flare.same (by omega)

theorem starts (h : Entry x j true) :
    Tide.Holds (run x 5) (j-7) (Flare.phase 3) (layer 0) := by
  obtain ⟨u,f⟩ := packet h
  constructor
  · intro i l
    rw [lower h _ (by omega)]
    split
    · exact Flare.same (by rw [show Flare.phase 3=163 by decide];omega)
    rcases (show i=j-9 ∨ i=j-8 by omega) with rfl|rfl
    · rw [show j-9-(j-7)= -2 by omega];decide
    rw [show j-8-(j-7)= -1 by omega];decide
  change Center.Reverse.word _ _ 10∈_
  rw [Flare.Cut.chip f (r:=2) (by omega) (by decide)]
  exact List.contains_iff_mem.mp (proof u).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Lead
