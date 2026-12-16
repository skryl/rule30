import Rule30.QueueDialSurgeAddress

/-! A growing series of two-way decision cells during one real generated write. Each test changes just one cell on a fresh copy. -/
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



private theorem falls (c : Clock) (k : Nat) : c.tap k+↑k<c.d := by
  induction k with
  | zero =>
    have p : c.tap 0<c.d := by
      apply Int.lt_of_not_ge
      intro g
      exact (c.change 0).1 (c.fixed _ _ g)
    omega
  | succ k ih => have := c.decrease k;omega

theorem growing (i j : Nat) :
    let u := joined i j
    Tide.rank u/2+97≤Tide.gap u := by
  intro u
  let k := Tide.rank u
  let c := (Depth.map u).runner
  have e : k/2≤2^(k-k/2) := by
    have z : k-k/2<2^(k-k/2) := Nat.lt_two_pow_self
    omega
  have a := QueueVeto.Stride.density c _ _ e
  rw [Nat.sub_add_cancel (by omega : k/2≤k)] at a
  have b := falls c (k-k/2)
  have f : Depth.boundary u+130≤Tide.origin u+↑k := (Tide.width i j).2
  change c.tap _+_ < Depth.boundary u-↑(Depth.delay u) at b
  change k/2+97≤(Tide.origin u-33-(c.tap k+↑(Depth.delay u))).toNat
  omega

def line (u : Word) (n : Nat) := Tide.gap u-(200+78*n)

theorem transit (i j n : Nat) (h : 206+156*n≤Tide.rank (joined i j)) :
    let u := joined i j
    let o := line u n
    o+156≤Tide.gap u ∧ dist u o=200+78*n ∧
      contact u o=Depth.delay u+167+52*n ∧ cell u o=Tide.origin u-66-26*↑n := by
  intro u o
  have a : Tide.rank u/2+97≤Tide.gap u := growing i j
  change 206+156*n≤Tide.rank u at h
  have b : o+156≤Tide.gap u := by unfold o line;omega
  have c : dist u o=200+78*n := by unfold dist o line;omega
  have v : cross (dist u o)=134+52*n := by
    rw [cross,c,show (200+78*n)%78=44 by omega,show time 44=82 by decide +kernel]
    omega
  have l : cell u o=Tide.origin u-↑(dist u o)+↑(cross (dist u o)) := (location i j o b).1
  unfold contact;omega

theorem relay (i j n : Nat) (h : 206+156*n≤Tide.rank (joined i j)) :
    let u := joined i j
    let o := line u n
    (Depth.stop u → observed u o=true ∧ Hit (Depth.runAt u) (Depth.report u) ∧ Quiet (column u o)) ∧
    (¬Depth.stop u → observed u o=false ∧ Quiet (Depth.runAt u) ∧ Hit (column u o) (Depth.report u)) := by
  intro u o
  have z : o+156≤Tide.gap u ∧ dist u o=200+78*n :=
    ⟨(transit i j n h).1,(transit i j n h).2.1⟩
  apply switch i j o z.1
  change dist u o%78=44
  omega

theorem head (i j : Nat) :
    let u := joined i j
    cell u 0=Tide.tap u+↑(contact u 0) ∧
    (observed u 0=true ↔ Depth.stop u) ∧
    (¬Depth.stop u → observed u 0=false ∧ Quiet (Depth.runAt u) ∧
      Hit (column u 0) (arrival u 0) ∧ arrival u 0≤Depth.report u+44) := by
  have l : 0+156≤Tide.gap (joined i j) :=
    Nat.le_trans (by decide : 0+156≤337) (Tide.enough i j).2.1
  exact ⟨by simp [cell],literal i j 0 l,gain i j 0 l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
