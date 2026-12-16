import Rule30.QueueDialTideFlight

/-! Every decision bit arrives on the physical generated-head ray during the same real five-bit append. The stationary detector does not use this location or date. -/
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


def contact (u : Word) := Depth.delay u+(33+cross (gap u))
def cell (u : Word) := tap u+↑(contact u)
def observed (u : Word) := run (Depth.encode.row u) (contact u) (cell u)

theorem date (i j : Nat) :
    let u := joined i j
    let q := Depth.map u
    q.visit (command u)<Depth.enters u ∧ Depth.enters u<contact u ∧
      contact u<q.visit (rank u) := by
  intro u q
  have t : q.visit (command u)<Depth.delay u := (Depth.executed i j).2.2.1
  have g : 2*Depth.delay u<Depth.timeAt u (rank u) := by
    obtain ⟨v,h⟩ := Depth.leadingPair i j
    unfold u;rw [h];exact timing v
  have h : gap u+200≤Depth.delay u ∧ 337≤gap u := ⟨(enough i j).1,(enough i j).2.1⟩
  have e := earlier (gap u) (by omega)
  change 2*Depth.delay u<q.visit (rank u) at g
  unfold Depth.enters contact
  omega

theorem location (i j : Nat) :
    let u := joined i j
    cell u=origin u-↑(gap u)+↑(cross (gap u)) ∧ cell u<origin u+10 := by
  intro u
  have f : 337≤gap u := (enough i j).2.1
  have h : origin u=ray u+↑(gap u)+33 := (enough i j).2.2.1
  have := earlier (gap u) (by omega)
  unfold cell contact
  unfold ray at h;omega

theorem sent (i j : Nat) :
    let u := joined i j
    Depth.stop u → Flare.Cut.PulseAt (run (Depth.map u).stage 33) (origin u) false := by
  intro u h
  have a := Copper.Loom.prepare (readyAt i j)
  have e : Depth.left (joined i j)=Depth.right (joined i j) :=
    (Depth.compare i j).mpr ((Copper.Loom.separated i j).mp h)
  have v := a.send (c:=false) (by simp;omega) (by unfold Copper.Loom.output;simp;omega)
  rw [Copper.Loom.change,if_neg (by decide),←run_add] at v
  exact v

theorem blocked (i j : Nat) :
    let u := joined i j
    ¬Depth.stop u → ∀t,16≤t → ∀z<origin u+10,
      run (Depth.map u).stage t z=Flare.bit (38+z+39*↑t) := by
  intro u h t l z g
  have a := Copper.Loom.prepare (readyAt i j)
  have e : Depth.left (joined i j)≠Depth.right (joined i j) :=
    fun y => h ((Copper.Loom.separated i j).mpr ((Depth.compare i j).mp y))
  have v := a.secure (c:=false) (by simp;omega) (by unfold Copper.Loom.output;simp;omega)
    g (t-16)
  rw [Copper.Loom.change,if_neg (by decide),←run_add,show 10+(6+(t-16))=t by omega,
    Nat.add_sub_of_le l] at v
  exact v

theorem literal (i j : Nat) : observed (joined i j)=true ↔ Depth.stop (joined i j) := by
  let u := joined i j
  have l : 78≤gap u := Nat.le_trans (by decide : 78≤337) (enough i j).2.1
  have z : observed u=run (Depth.map u).stage (33+cross (gap u)) (cell u) := by
    rw [observed,Depth.installed,contact,run_add];rfl
  change observed u=true ↔ Depth.stop u
  rw [z]
  constructor
  · intro a
    apply Classical.byContradiction
    intro h
    rw [blocked i j h _ (by omega) _ (location i j).2,(location i j).1,
      Flare.same (j:=(47:Int)+40*↑(cross (gap u))-↑(gap u))
        (by unfold u origin Flare.Mill.base;omega),low _ l] at a
    contradiction
  intro h
  rw [(location i j).1,run_add]
  exact high (sent i j h) _ l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
