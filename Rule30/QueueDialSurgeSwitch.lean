import Rule30.QueueDialSurgeVeto

/-! At every crossing of residue 44 the observed bit controls the same report on both branches. Changing a high vetoes forever. Changing a low gives the exact nominal first hit. -/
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



theorem loss (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    dist u o%78=44 → Depth.stop u → Quiet (column u o) := by
  intro u r h t
  rw [column,splice]
  split
  · rename_i e
    apply ((Depth.sense i j).2.1 h).1.1
    have a : dist u o+200≤Depth.delay u := (enough i j o bnd).1
    have z : 156≤dist u o := (enough i j o bnd).2.1
    have f := earlier (dist u o) (by omega)
    change t<Depth.report u
    unfold contact at e
    unfold Depth.report Flare.Mill.Socket.deadline Depth.index Depth.left Depth.right Depth.offset
    omega
  have g : cell u o=Tide.origin u-↑(dist u o)+↑(cross (dist u o)) := (location i j o bnd).1
  have f : 65≤cell u o := (placement i j o bnd).1
  have s : Flare.Cut.PulseAt (run (Depth.map u).stage 33) (Tide.origin u) false := Tide.sent i j h
  have b := localLoss s (dist u o) (enough i j o bnd).2.1 r (by omega) (t-contact u o)
  have a : run (Depth.map u).board (contact u o)=
      run (run (Depth.map u).stage 33) (cross (dist u o)) := by
    rw [contact,run_add,run_add];rfl
  rw [trace,altered,Seal.Layout.edited,a,g,b,Flare.Mill.Socket.clock]
  unfold contact Depth.delay Tide.origin Flare.Mill.base at *
  exact Flare.same (by omega)

theorem switch (i j o : Nat) (bnd : o+156≤Tide.gap (joined i j)) :
    let u := joined i j
    dist u o%78=44 →
      ((Depth.stop u → observed u o=true ∧ Hit (Depth.runAt u) (Depth.report u) ∧ Quiet (column u o)) ∧
       (¬Depth.stop u → observed u o=false ∧ Quiet (Depth.runAt u) ∧ Hit (column u o) (Depth.report u))) := by
  intro u r
  constructor
  · intro h
    exact ⟨(literal i j o bnd).mpr h,((Depth.sense i j).2.1 h).1,loss i j o bnd r h⟩
  intro h
  have a : arrival u o=Depth.report u := by
    rw [arrival,shift,r,show (sample 44).shift=0 by decide +kernel]
    simp
  rw [←a]
  obtain ⟨e,f,s,_⟩ := gain i j o bnd h
  exact ⟨e,f,s⟩

def nearest (u : Word) := (Tide.gap u-44)%78

theorem selected (i j : Nat) :
    let u := joined i j
    nearest u≤77 ∧ nearest u+156≤Tide.gap u ∧ dist u (nearest u)%78=44 := by
  intro u
  have h : 337≤Tide.gap u := (Tide.enough i j).2.1
  unfold nearest dist;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
