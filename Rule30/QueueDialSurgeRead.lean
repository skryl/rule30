import Rule30.QueueDialSurgeLaunch

/-! Throughout a strip of moving rays starting at the active head, one high at the carrier crossing suffices for a first report on any negative input. -/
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

open Tide (Shape Holds Safe next command rank tap gap ray origin)
open Packet (Has evolve agree)

def dist (u : Word) (o : Nat) := Tide.gap u-o

theorem enough (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    dist u o+200≤Depth.delay u ∧ 156≤dist u o ∧
    Tide.origin u=Tide.ray u+↑o+↑(dist u o)+33 ∧ 20<Tide.ray u+↑o := by
  dsimp only
  have h := Tide.enough i j
  dsimp only at h
  unfold dist;omega

def contact (u : Word) (o : Nat) := Depth.delay u+(33+cross (dist u o))
def cell (u : Word) (o : Nat) := Tide.tap u+↑o+↑(contact u o)
def observed (u : Word) (o : Nat) := run (Depth.encode.row u) (contact u o) (cell u o)

theorem date (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    let q := Depth.map u
    q.visit (Tide.command u)<Depth.enters u ∧ Depth.enters u<contact u o ∧
      contact u o<q.visit (Tide.rank u) := by
  intro u q
  have t : q.visit (Tide.command u)<Depth.delay u := (Depth.executed i j).2.2.1
  have g : 2*Depth.delay u<Depth.timeAt u (Tide.rank u) := by
    obtain ⟨v,h⟩ := Depth.leadingPair i j
    unfold u;rw [h];exact Tide.timing v
  have h : dist u o+200≤Depth.delay u ∧ 156≤dist u o := ⟨(enough i j o bnd).1,(enough i j o bnd).2.1⟩
  have e := earlier (dist u o) (by omega)
  change 2*Depth.delay u<q.visit (Tide.rank u) at g
  unfold Depth.enters contact
  omega

theorem location (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    cell u o=Tide.origin u-↑(dist u o)+↑(cross (dist u o)) ∧ cell u o<Tide.origin u+10 := by
  intro u
  have f : 156≤dist u o := (enough i j o bnd).2.1
  have h : Tide.origin u=Tide.ray u+↑o+↑(dist u o)+33 := (enough i j o bnd).2.2.1
  have := earlier (dist u o) (by omega)
  unfold cell contact
  unfold Tide.ray at h;omega

theorem literal (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) : observed (joined i j) o=true ↔ Depth.stop (joined i j) := by
  let u := joined i j
  have l : 78≤dist u o := Nat.le_trans (by decide : 78≤156) (enough i j o bnd).2.1
  have z : observed u o=run (Depth.map u).stage (33+cross (dist u o)) (cell u o) := by
    rw [observed,Depth.installed,contact,run_add];rfl
  change observed u o=true ↔ Depth.stop u
  rw [z]
  constructor
  · intro a
    apply Classical.byContradiction
    intro h
    rw [Tide.blocked i j h _ (by omega) _ (location i j o bnd).2,(location i j o bnd).1,
      Flare.same (j:=(47:Int)+40*↑(cross (dist u o))-↑(dist u o))
        (by unfold u Tide.origin Flare.Mill.base;omega),low _ l] at a
    contradiction
  intro h
  rw [(location i j o bnd).1,run_add]
  exact high (Tide.sent i j h) _ l


def altered (u : Word) (o : Nat) := (Depth.map u).edited (contact u o) (cell u o)
def column (u : Word) (o : Nat) := splice (Depth.runAt u) (trace (altered u o) 2) (contact u o)
def arrival (u : Word) (o : Nat) := Depth.report u+11*shift (dist u o)

theorem placement (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    let p := phaseAt (dist u o%78)
    65≤cell u o ∧ cell u o+50<Tide.origin u+10 ∧
      p%143=(38+cell u o+39*↑(contact u o))%143 ∧
      (arrival u o:Int)=↑(contact u o)+↑(delay (dist u o))+17+2*(cell u o-↑(distance (dist u o))-9) := by
  intro u p
  have h : cell u o=Tide.origin u-↑(dist u o)+↑(cross (dist u o)) := (location i j o bnd).1
  have f : Tide.origin u=Tide.ray u+↑o+↑(dist u o)+33 := (enough i j o bnd).2.2.1
  have r : 20<Tide.ray u+↑o := (enough i j o bnd).2.2.2
  obtain ⟨e,_,_,q,a,b⟩ := response (dist u o) ((enough i j o bnd).2.1)
  unfold arrival Depth.report Flare.Mill.Socket.deadline contact p
  unfold Tide.origin Flare.Mill.base at *
  unfold Depth.delay
  omega

theorem gain (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    ¬Depth.stop u → observed u o=false ∧ Quiet (Depth.runAt u) ∧
      Hit (column u o) (arrival u o) ∧ arrival u o≤Depth.report u+44 := by
  intro u h
  have g : Quiet (Depth.runAt u) := ((Depth.sense i j).2.2 h).1
  have v : observed u o=false := Bool.eq_false_iff.mpr fun y => h ((literal i j o bnd).mp y)
  obtain ⟨e,w,b,_,_,_⟩ := response (dist u o) ((enough i j o bnd).2.1)
  let p := phaseAt (dist u o%78)
  have y : 65≤cell u o ∧ cell u o+50<Tide.origin u+10 ∧
      p%143=(38+cell u o+39*↑(contact u o))%143 ∧
      (arrival u o:Int)=↑(contact u o)+↑(delay (dist u o))+17+2*(cell u o-↑(distance (dist u o))-9) :=
    placement i j o bnd
  refine ⟨v,g,trigger (x:=run (Depth.map u).board (contact u o)) ?_ w y.1 y.2.2.1 g y.2.2.2,
    by unfold arrival;omega⟩
  intro z k
  have t : z<Tide.origin (joined i j)+10 := by change z<Tide.origin u+10;omega
  rw [contact,run_add]
  change run (Depth.map u).stage _ _=_
  rw [Tide.blocked i j h _ (by omega) _ t]
  exact Flare.same (by unfold contact Depth.delay at *;omega)


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
