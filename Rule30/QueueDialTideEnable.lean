import Rule30.QueueDialTideLock

/-! During the live write, 28 to 170 ticks before the equality bit reaches the rank, the same rank still carries an enabling high. -/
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


def wait (m : Nat) : Nat :=
  cross m-28-((118*((47:Int)+40*(↑(cross m)-28)-↑m-34))%143).toNat
def enable (u : Word) := Depth.delay u+(33+wait (gap u))
def pin (u : Word) := tap u+↑(enable u)

theorem position (m : Nat) (l : 337≤m) :
    28+wait m≤cross m ∧ cross m≤wait m+170 ∧
    (47+40*↑(wait m)-(m:Int))%143=34 ∧ 3*wait m+40≤2*m := by
  have q := ready ⟨m%78,by omega⟩
  have a : time (m%78)+time (m%78)/2=78+m%78+pos (m%78) := q.2.2.1
  have b : pos (m%78)<19 := by
    have g : ∀i : Fin 78,pos i.val<19 := by decide +kernel
    exact g ⟨m%78,by omega⟩
  unfold wait cross time at *
  omega

theorem enableDate (i j : Nat) :
    let u := joined i j
    Depth.enters u<enable u ∧ enable u+28≤contact u ∧ contact u≤enable u+170 ∧
      20<pin u ∧ pin u=origin u-↑(gap u)+↑(wait (gap u)) := by
  intro u
  have z : origin u=ray u+↑(gap u)+33 := (enough i j).2.2.1
  have l : 20<ray u := (enough i j).2.2.2
  have e := position (gap u) (enough i j).2.1
  unfold ray at z l
  unfold Depth.enters pin enable contact
  omega

theorem clean {x : Row} {a : Int} (h : Flare.Cut.PulseAt x a false)
    (m : Nat) (l : 337≤m) : Base (run x (wait m)) (a-↑m+↑(wait m)+7) 41 := by
  let n := wait m/26
  let r := wait m%26
  have e := position m l
  intro i g
  rw [show wait m=26*n+r by unfold n r;omega,run_add,
    (h.flight n).1.below _ _ (by unfold r n;omega)]
  exact Flare.same (by unfold r n;omega)

theorem armed (i j : Nat) :
    let u := joined i j
    Base (run (Depth.map u).board (enable u)) (pin u+7) 41 := by
  intro u
  have e : pin u=origin u-↑(gap u)+↑(wait (gap u)) := (enableDate i j).2.2.2.2
  have l : 337≤gap u := (enough i j).2.1
  rw [enable,run_add]
  change Base (run (Depth.map u).stage _) _ _
  by_cases h : Depth.stop u
  · rw [run_add,e]
    exact clean (sent i j h) _ l
  have p := position (gap u) l
  intro k g
  rw [blocked i j h _ (by omega) k (by change k<origin u+10;omega)]
  apply Flare.same
  have z : (origin u-9)%143=0 := by unfold origin Flare.Mill.base;omega
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
