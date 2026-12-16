import Rule30.QueueDialTideEnable

/-! One separate experiment clears the actual high at the running head, then continues by Rule 30. Nothing else is edited. -/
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


def edited (u : Word) := (Depth.map u).edited (enable u) (pin u)
def trial (u : Word) (t : Nat) :=
  if t<enable u then run (Depth.map u).board t else run (edited u) (t-enable u)
def column (u : Word) (t : Nat) := trial u t 2

theorem reads (i j : Nat) :
    let u := joined i j
    run (Depth.encode.row u) (enable u) (pin u)=true := by
  intro u
  have h : Base (run (Depth.map u).board (enable u)) (pin u+7) 41 := armed i j
  rw [Depth.installed,h _ (by omega),show 41+(pin u-(pin u+7))=34 by omega]
  decide

theorem phase (i j : Nat) :
    let u := joined i j
    (38+pin u+39*↑(enable u))%143=34 := by
  intro u
  have h : (47+40*↑(wait (gap u))-(gap u:Int))%143=34 :=
    (position (gap u) (enough i j).2.1).2.2.1
  have e : pin u=origin u-↑(gap u)+↑(wait (gap u)) := (enableDate i j).2.2.2.2
  rw [e,enable,Depth.delay,origin,Flare.Mill.base]
  omega

theorem quiet (i j : Nat) : Quiet (column (joined i j)) := by
  let u := joined i j
  change Quiet (column u)
  intro t
  rw [column,trial]
  split
  · rename_i e
    by_cases h : Depth.stop u
    · have a := ((Depth.sense i j).2.1 h).1
      apply a.1
      have m : enable u+28≤contact u := (enableDate i j).2.1
      have f : 337≤gap u := (enough i j).2.1
      have q : gap u+200≤Depth.delay u := (enough i j).1
      have z := earlier (gap u) (by omega)
      change t<Depth.report u
      unfold contact at m
      unfold Depth.report Flare.Mill.Socket.deadline Depth.index Depth.left Depth.right Depth.offset
      omega
    exact ((Depth.sense i j).2.2 h).1 t
  rename_i e
  have p : 20<pin u := (enableDate i j).2.2.2.1
  have b : (38+pin u+39*↑(enable u))%143=34 := phase i j
  have a : Base (run (Depth.map u).board (enable u)) (pin u+7) 41 := armed i j
  rw [edited,Seal.Layout.edited,change a p,Flare.Mill.Socket.clock]
  exact Flare.same (by omega)

theorem single (i j : Nat) :
    let u := joined i j
    ∀t,enable u≤t → Rightmost (trial u t) (run (Depth.encode.row u) t) (tap u+↑t) := by
  intro u t h
  have p : Rightmost (edited u) (run (Depth.map u).board (enable u)) (pin u) := by
    refine ⟨by simp [edited,Seal.Layout.edited,Flare.Copy.flip],?_⟩
    intro z g
    rw [edited,Seal.Layout.edited,Flare.Copy.flip,if_neg (by omega)]
  have z := p.after (t-enable u)
  rw [←run_add,Nat.add_sub_of_le h,show pin u+↑(t-enable u:Nat)=tap u+↑t by unfold pin;omega] at z
  rw [Depth.installed,trial,if_neg (by omega)]
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
