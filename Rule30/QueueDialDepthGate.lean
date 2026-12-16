import Rule30.QueueDialDepthLayout

/-! The physical AND after a genuine generation decides whether to launch. The comparison is parallel to the tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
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


def index (u : Word) := min (left u) (right u)
def site (u : Word) := Copper.Loom.contact (index u)
def enters (u : Word) := delay u+10
def report (u : Word) := delay u+deadline (index u)
def runAt (u : Word) := trace (map u).board 2
def diagnostic (u : Word) := (map u).join (Copper.Loom.column (map u).stage (index u) true)
def stop (u : Word) := ForwardLoom.Bobbin.Fifo.Depth.stops (loadXY u)

theorem doors (i j : Nat) :
    let u := joined i j
    0<left u ∧ 0<right u ∧ Flare.Mill.base (max (left u) (right u))+43≤boundary u := by
  dsimp only
  rw [left,right,Copper.Loom.parsed,boundary,shapeXY]
  dsimp only;unfold Flare.Mill.base offset;omega

theorem masks (i j : Nat) :
    let u := joined i j
    ∀z<Flare.Mill.base (max (left u) (right u))+43,(map u).stage z=mask u z := by
  intro u z h
  exact (map u).stageEq z (Int.lt_of_lt_of_le h (doors i j).2.2)

theorem range (i j : Nat) :
    let u := joined i j
    site u-↑(10:Nat)≤boundary u ∧ boundary u≤site u-↑(10:Nat)+↑(opening u+1) := by
  intro u
  have p : Flare.Mill.base (max (left u) (right u))+43≤boundary u := (doors i j).2.2
  have a : 9≤u.length := by unfold u;rw [shapeXY];omega
  unfold site Copper.Loom.contact index opening
  rw [span]
  constructor
  · unfold Flare.Mill.base at *;omega
  unfold boundary Flare.Mill.base left right
  omega

theorem flip (u : Word) :
    (map u).edited (enters u) (site u)=Copper.Loom.change (map u).stage (index u) true := by
  rw [Seal.Layout.edited,enters,run_add]
  rfl

theorem sense (i j : Nat) :
    let u := joined i j
    (run (map u).board (enters u) (site u)=true ↔ stop u) ∧
    (stop u → Hit (runAt u) (report u) ∧ Quiet (diagnostic u)) ∧
    (¬stop u → Quiet (runAt u) ∧ Hit (diagnostic u) (report u)) := by
  intro u
  have h : Copper.Loom.inputs (map u).stage (left u) (right u) := by
    intro z l
    exact masks i j _ (by unfold u Flare.Mill.base at *;omega)
  obtain ⟨a,b,c⟩ := Copper.Loom.decision h (doors i j).1 (doors i j).2.1
  have f : left u=right u ↔ stop u :=
    (compare i j).trans (Copper.Loom.separated i j).symm
  refine ⟨?_,?_,?_⟩
  · rw [enters,run_add]
    change run (map u).stage 10 (Copper.Loom.contact (min (left u) (right u)))=true ↔ _
    rw [a,decide_eq_true_eq,f]
  · intro e
    have g := b (f.mpr e)
    rw [diagnostic,report,index,Nat.min_eq_left (Nat.le_of_eq (f.mpr e))]
    exact ⟨(map u).shiftHit g.1,(map u).joinQuiet g.2⟩
  intro e
  have g := c (fun q => e (f.mp q))
  exact ⟨(map u).shiftQuiet g.1,(map u).joinHit g.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
