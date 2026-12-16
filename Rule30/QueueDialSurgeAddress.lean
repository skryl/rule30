import Rule30.QueueDialSurgeSwitch

/-! Changing the single bit at any certified crossing rejects every subsequent authentic address regardless of the prospective tape. -/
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


private theorem reject {c : Clock} {t n k m : Nat} {x : Row} {r : Int} {v w : Word}
    (q : c.E+t=age n w) (e : Rightmost x (c.row t) r) (h : k≤n) (a : c.tap k≤r) (b : r≤c.d) :
    ¬parse c m x n v=true := by
  intro g
  have g' := (Coupler.Rank.shared q e g b
    (by unfold Binary.bits;omega : n+1≤Binary.bits c m n v)).mp (by rw [Binary.digit,Binary.digit])
  have := c.decreasing (by omega : k<n+1)
  omega

theorem rejected (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    let q := Depth.map u
    ∀n,Tide.rank u≤n → live bob (loadXY u) n → ∀m v,
      ¬parse q.runner m (q.sample (contact u o) (cell u o) n) n v=true := by
  intro u q n h l m v
  have t : contact u o<q.visit (Tide.rank u) := (date i j o bnd).2.2
  have y : q.visit (Tide.rank u)≤q.visit n := by
    rcases Nat.eq_or_lt_of_le h with b|b
    · rw [b];exact Nat.le_refl _
    exact Nat.le_of_lt (q.rising n _ l b)
  have z := q.changed (contact u o) (cell u o) n (by omega)
  rw [cell,Int.add_sub_cancel,←q.active] at z
  have p : Flare.Mill.base (max (Depth.left u) (Depth.right u))+43≤Depth.boundary u := (Depth.doors i j).2.2
  have c : Tide.origin u=Tide.ray u+↑o+↑(dist u o)+33 := (enough i j o bnd).2.2.1
  have f : Tide.tap u+↑o≤q.runner.d := by
    change Tide.tap u+↑o≤Depth.boundary u-↑(Depth.delay u)
    unfold Tide.origin Tide.ray Depth.index Flare.Mill.base at *
    omega
  exact reject (Binary.reaches (c:=q.runner) rfl l).2.1 z h (by change Tide.tap u≤Tide.tap u+↑o;omega) f


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
