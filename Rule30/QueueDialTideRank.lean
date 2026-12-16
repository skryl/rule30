import Rule30.QueueDialTideCross

/-! The activated rank lies well inside the periodic approach, a bounded flight away on the scale of a single generated write. -/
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


def command (u : Word) := Depth.opening u
def rank (u : Word) := command u+1
def tap (u : Word) := (Depth.map u).runner.tap (rank u)
def ray (u : Word) : Int := tap u+↑(Depth.delay u)
def origin (u : Word) := Flare.Mill.base (Depth.index u)
def gap (u : Word) := (origin u-33-ray u).toNat

theorem moved (c : Clock) (t k : Nat) :
    Rightmost (frame (run c.x t) (c.P*2^k)) (run c.x t) (c.tap k+↑t) := by
  have d := (c.change k).after t
  have h (i : Int) : run (c.row (2^k)) t i=frame (run c.x t) (c.P*2^k) i := by
    unfold Clock.row frame
    rw [←run_add,Nat.add_comm,run_add]
    clear d
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
      simp only [show i-1+↑(c.P*2^k)=i+↑(c.P*2^k)-1 by omega,
        show i+1+↑(c.P*2^k)=i+↑(c.P*2^k)+1 by omega]
  rw [←show run (c.row (2^k)) t=frame (run c.x t) (c.P*2^k) from funext h]
  exact d

theorem long (i : Nat) : 4≤(tree (2*i)).length := by
  have e := (Copper.Loom.length (2*i)).1
  have l : 5^1≤5^(2*i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem either (i : Nat) : (tree (2*i)).length=4 ∨ 124≤(tree (2*i)).length := by
  by_cases h : i=0
  · rw [h];left;rfl
  have e := (Copper.Loom.length (2*i)).1
  have l : 5^3≤5^(2*i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  right;omega

theorem width (i j : Nat) :
    let u := joined i j
    286≤Depth.count u ∧ Depth.boundary u+130≤origin u+↑(rank u) := by
  have := long i
  have := long j
  have := either i
  have := either j
  dsimp only
  unfold origin rank command Depth.opening Depth.boundary Depth.index Depth.left Depth.right
  rw [Depth.span,Depth.shapeXY,Copper.Loom.parsed]
  dsimp only;unfold Flare.Mill.base;omega

private theorem falls (c : Clock) (k : Nat) : c.tap k+↑k<c.d := by
  induction k with
  | zero =>
    have p : c.tap 0<c.d := by
      apply Int.lt_of_not_ge
      intro g
      exact (c.change 0).1 (c.fixed _ _ g)
    omega
  | succ k ih => have := c.decrease k;omega

theorem distant (i j : Nat) : ray (joined i j)+370≤origin (joined i j) := by
  let u := joined i j
  let c := (Depth.map u).runner
  have z : 293≤rank u := by
    have l : 286≤Depth.count u := (width i j).1
    unfold rank command Depth.opening;omega
  have a : 244≤2^(rank u-244) := Nat.le_trans (by decide : 244≤2^8)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have y := QueueVeto.Stride.density c _ _ a
  rw [Nat.sub_add_cancel (by omega : 244≤rank u)] at y
  have f := falls c (rank u-244)
  have b : Depth.boundary u+130≤origin u+↑(rank u) := (width i j).2
  change c.tap _+_ < Depth.boundary u-↑(Depth.delay u) at f
  change c.tap (rank u)+↑(Depth.delay u)+370≤origin u
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
