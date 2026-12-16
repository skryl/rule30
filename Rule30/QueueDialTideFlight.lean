import Rule30.QueueDialTideRank

/-! The active rank can be arbitrarily deep, yet every crossing fits far inside the same command. -/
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


def masks (i j : Nat) := Copper.Loom.inputs (Depth.map (joined i j)).stage
  (Depth.left (joined i j)) (Depth.right (joined i j))

theorem readyAt (i j : Nat) : masks i j := by
  intro z l
  exact Depth.masks i j z (by unfold Flare.Mill.base at *;omega)

theorem flank (i j : Nat) :
    let u := joined i j
    Base (Depth.map u).stage (origin u+10) 57 :=
  (Copper.Loom.prepare (readyAt i j)).lower

theorem near (i j : Nat) :
    let u := joined i j
    origin u-134<ray u+2*↑(Depth.pace u*2^rank u) := by
  intro u
  let y := (Depth.map u).stage
  have w : Binary.Drift.West y (origin u-134) 143 := by
    refine ⟨by decide,?_⟩
    intro z h
    have e : Base y (origin u+10) 57 := flank i j
    rw [e _ (by omega),e _ (by omega)]
    exact Flare.same (by omega)
  exact Binary.Drift.rightmost w (moved (Depth.map u).runner (Depth.delay u) (rank u))

theorem enough (i j : Nat) :
    let u := joined i j
    gap u+200≤Depth.delay u ∧ 337≤gap u ∧ origin u=ray u+↑(gap u)+33 ∧ 20<ray u := by
  intro u
  have d : ray u+370≤origin u := distant i j
  have z : origin u-134<ray u+2*↑(Depth.pace u*2^rank u) := near i j
  have l : 286≤Depth.count u := (width i j).1
  have p : Depth.pace u*2^rank u≤Depth.cycles u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) (by unfold rank command Depth.opening;omega))
  have q : 4≤Depth.cycles u :=
    Nat.le_trans (Nat.le_trans (by decide : 4≤2^2)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤2*Depth.count u-3)))
      (Nat.le_mul_of_pos_left _ (Depth.periodPositive u))
  have h : 9+286*↑(Depth.delay u)≤origin u := by
    unfold origin Flare.Mill.base Depth.index Depth.left Depth.right Depth.offset
    omega
  unfold gap Depth.delay at *
  omega

theorem timing (v : Word) :
    let u := false::true::v
    2*Depth.delay u<Depth.timeAt u (rank u) := by
  intro u
  have b : steps (loadXY u) (rank u)=Depth.rest v++X := Depth.following _
  have g : 3≤Depth.count u := by unfold u;rw [Depth.span,List.length_cons,List.length_cons];omega
  have h := (Depth.bounds (rank u) (Depth.rest v++X)).1
  have y : rank u+(Depth.rest v++X).length=2*Depth.count u+5 := (Depth.widths _).2
  rw [y,show 2*Depth.count u+5=2*Depth.count u-3+8 by omega,
      Nat.pow_add,←Depth.beat,show 2^8=256 by decide] at h
  have s : age 0 (loadXY u)≤5*Depth.beat u := by
    refine Nat.le_trans (Depth.bounds _ _).2 (Nat.mul_le_mul_left _ ?_)
    rw [Nat.zero_add,←Depth.count]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q : 0<Depth.beat u := Nat.two_pow_pos _
  change 2*(143*(Depth.pace u*Depth.beat u))<Depth.pace u*
    (age _ (steps (loadXY u) (rank u))-age 0 (loadXY u))
  rw [←Nat.mul_assoc 2,Nat.mul_left_comm _ (Depth.pace u),b]
  apply Nat.mul_lt_mul_of_pos_left _ (Depth.periodPositive u)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
