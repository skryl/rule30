import Rule30.PentaTollEastStrikeGridControl

/-! Five distinct launch phases from the five Toll packets. The new
two-command lead emits only on packet 1 and preserves the distinction
between packets 3 and 4. They differ at site 7 alone. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Quint
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open HiddenTile.Fir (view)
open Ivy.Bud (Stored)
open Two.Feedback.Control
open Routing.Op (Pins)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 1000

abbrev Label := Two.Feedback.Five.State
def lead := [27566,286418]
def phase (i : Label) : Holly.Phase := [6,0,8,5,3][i.val]!
def high (i : Label) := decide (i=1)

theorem guards : Dense.safe 27566=true ∧ Dense.safe 286418=true := by decide +kernel
theorem safe : lead.all Dense.safe=true := by simp [lead,guards.1,guards.2]
theorem distinct (i j : Label) : phase i=phase j ↔ i=j := by decide +revert +kernel

def chart (i : Label) : Nat × String × Dense.Steps := [
  (7,"33313",[(9,"33331"),(9,"33331"),(11,"33331"),(14,"33313"),(15,"13333"),(14,"33331")]),
  (9,"31333",[(8,"31333"),(11,"31333"),(12,"31333"),(12,"33331"),(11,"33133"),(12,"33331")]),
  (9,"33331",[(10,"33313"),(11,"31333"),(11,"33133"),(12,"31333"),(12,"33331"),(11,"33133")]),
  (8,"13333",[(11,"33133"),(13,"33331"),(10,"31333"),(12,"33133"),(11,"33331"),(11,"33133")]),
  (11,"31333",[(10,"33133"),(12,"33313"),(12,"33331"),(13,"33331"),(13,"33331"),(16,"33331")])][i.val]!

def count (i : Label) := (chart i).1
def word (i : Label) := evolve (join 1 19 27566 (Two.Feedback.Five.packet i)) 13
def second (i : Label) := (chart i).2.2.head!
def nextWord (i : Label) := evolve (join 1 19 286418 (word i)) 13

theorem paths (i : Label) :
    Ivy.Bud.check (count i) (word i) [27566]
      [(count i,(chart i).2.1)] 8 (Two.Feedback.Five.packet i)=true ∧
    Ivy.Bud.check (second i).1 (nextWord i) [286418]
      [second i] (count i) (word i)=true ∧
    Ivy.Bud.check (Holly.width (phase i))
      (Holly.data (phase i)) Strike.second
      (chart i).2.2.tail (second i).1 (nextWord i)=true :=
  by decide +revert +kernel

theorem actual (i : Label) :
    5≤count i ∧ (evolve (join 1 19 286418 (word i)) 6).testBit 11=high i :=
  by decide +revert +kernel

def Loaded (x y : Row) (i : Label) :=
  Two.Feedback.Five.Held x (Dense.load lead (Holly.batch Strike.second y)) i

variable {x y : Row} {i : Label} {n : Nat}

theorem Loaded.middle (h : Loaded x y i) :
    Stored (Recurrent.frame x 1) (Dense.load [286418] (Holly.batch Strike.second y))
      (count i) (word i) := by
  have p : [27566].all Dense.safe=true := by simp [guards.1]
  have u := Filter.isolate (u:=27566) (v:=286418) (s:=i)
    (y:=Holly.batch Strike.second y) h
  exact Stored.route p u (paths i).1

theorem Loaded.pulse (h : Loaded x y i) : run x 19 (-8)=high i := by
  have a := h.middle
  rw [Dense.load,Dense.load] at a
  obtain ⟨f,_⟩ := Routing.Op.readied (Dense.shielded guards.2) a.base
  have z : Has (Recurrent.frame x 1) (-19) 19 286418 := f
  have b := (z.append a.word).after (m:=12) 6 (by have := (actual i).1;omega) 11 (by decide)
  have u : Recurrent.frame x 1=view (run x 13) (-6) := by
    funext j
    rw [Recurrent.frame,view]
    congr 1 <;> omega
  rw [u,Fir.view_run,view,←run_add] at b
  exact b.symm.trans (actual i).2

theorem Loaded.launch (h : Loaded x y i) :
    Holly.Held (view (run (run x 19) 72) (-42)) y (phase i) := by
  have p : [286418].all Dense.safe=true := by simp [guards.2]
  have b := Stored.route p h.middle (paths i).2.1
  have a := Holly.route Strike.guards.2.2 b (paths i).2.2
  have r : Recurrent.frame (Recurrent.frame (Recurrent.frame x 1) 1) Strike.second.length=
      view (run (run x 19) 72) (-42) := by
    rw [←Recurrent.frame_add,←Recurrent.frame_add,←run_add]
    funext j
    rw [Recurrent.frame,view,show Strike.second.length=5 by rfl]
    congr 1 <;> omega
  change Holly.Held (Recurrent.frame (Recurrent.frame (Recurrent.frame x 1) 1)
    Strike.second.length) y (phase i) at a
  rwa [r] at a

def primary (y : Row) := Dense.load lead (Holly.batch Strike.second (target y))

theorem primaryPins (h : Pins x n y) : Pins (primary x) (14915+n) (primary y) := by
  rw [show 14915+n=19*lead.length+(14877+n) by
    change 14915+n=19*2+(14877+n);omega]
  apply Dense.pins safe
  intro j l u
  apply Holly.Home.batchSame _ Strike.guards.2.2 u
  intro r b c
  change j+19*↑(5:Nat)≤r at b
  exact targetPins h r (by omega) c

end Rule30.Penta.Toll.East.StrikeGrid.Quint
