import Rule30.BobbinPinDescendants

/-! The alarm on 11 becomes permanently insensitive to all cells east of a fixed boundary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def shut := gate+2+42
def edge := hub+11

theorem locked : Locked (run (row true true) shut) hub 46 := by
  have z := mounted (run (row true true) gate) (by rw [physical];exact (assembled _ _).1)
  have h : run (run (row true true) gate) 2 (hub+31)=true :=
    z.2.trans (operands true true).2.2
  rw [shut,run_add,run_add]
  exact (z.1.block h).2

theorem closed {x y : Row} (h : Locked x hub t) (e : ∀ j≤edge,y j=x j) :
    Locked y hub t := by
  obtain ⟨p,k,u,g⟩ := h
  refine ⟨fun i => ?_,k,u,fun i l => ?_⟩
  · rw [e _ (by unfold edge;omega),p]
  rw [e _ (by unfold edge;omega),g _ l]

theorem silent {x : Row} (h : Locked x hub t) : ¬Watched.alarm.fires x := by
  rw [atZero,show (0:Int)=hub-41*↑count by unfold hub;omega]
  exact h.forever count 0

theorem silentForever (z : Nat → Row)
    (h : ∀ j≤edge,z 0 j=run (row true true) shut j)
    (e : ∀ t,∀ j≤edge,z (t+1) j=step (z t) j) (n : Nat) : ¬Watched.alarm.fires (z n) := by
  have s : Locked (z n) hub (46+n) := by
    induction n with
    | zero => exact closed locked h
    | succ n ih => exact closed ih.step.2 (e n)
  exact silent s

theorem retains {z : Row} (h : Locked z hub t) (k : Nat) :
    Locked (run z k) hub (t+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.step.2

theorem immune (l : shut≤t) {x : Row}
    (h : ∀ j≤edge,x j=run (row true true) t j) (n : Nat) :
    ¬Watched.alarm.fires (run x n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have s := retains locked k
  rw [←run_add] at s
  rw [atZero,show (0:Int)=hub-41*↑count by unfold hub;omega]
  exact (closed s h).forever count n

theorem lateEdit (l : shut≤t) {j : Int} (h : edge<j) (n : Nat) :
    ¬Watched.alarm.fires (QueueVeto.Frontier.Trace.edit (row true true) t j n) := by
  rw [QueueVeto.Frontier.Trace.edit]
  split
  · exact (ordinary true true).2 rfl _
  exact immune l (fun _ e => CyclicScan.Duet.change.other _ _ _ (by omega)) _

theorem readTooLate (n : Nat) :
    ¬Watched.alarm.fires (QueueVeto.Frontier.Trace.edit (row true true)
      (returnDate true) (point (returnDate true) pin) n) :=
  lateEdit (by decide +kernel) (by decide +kernel) n

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
