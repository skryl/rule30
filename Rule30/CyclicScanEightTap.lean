import Rule30.CyclicScanEightRun
import Rule30.CompassSirenRetryTime
import Rule30.CompassQueueLampMark
import Rule30.CompassQueueDiagonalSerial

/-! The existing external moving Queue observer on a single Rule 30 orbit applies to every machine. At a genuine command opening, one raw cell gives its front bit. Earlier queue positions become front bits without any reset. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

namespace Motion
open Rotor.Front.Pair.Compass
open Ruler (frame)
open HiddenTile.Ivy.Fifo (tick takeOne table)

def seed (m : Machine) (b : Bool) (s : State) := (Queue.code (program m)).row (input b s)
def report (m : Machine) (x : Row) :=
  ∃n t, Queue.Report 8 (Queue.data (program m)).length x n t

theorem detects (m : Machine) (b : Bool) (s : State) :
    report m (seed m b s) ↔ drains m b s :=
  (Queue.observer (program m) (input b s)).symm.trans (stops m b s)

def panel (m : Machine) := Queue.panel (program m)
def Visit (m : Machine) (b : Bool) (s : State) (t u : Nat) :=
  Siren.Visit (program m) (seed m b s) t u

def moment (m : Machine) (t u : Nat) := u+(panel m).P*Queue.skip (3*t) false
def sample (m : Machine) (b : Bool) (s : State) (t u : Nat) :=
  run (seed m b s) (moment m t u) ((panel m).tap (3*t+1)+↑(moment m t u))

def Reads (m : Machine) (b : Bool) (s : State) (t : Nat) (a : Bool) :=
  (∃u≥t, Visit m b s t u) ∧ ∀u, Visit m b s t u → sample m b s t u=a

variable {m : Machine} {b : Bool} {s : State} {t u : Nat}

theorem real (e : line (program m) (input b s) t≠[]) : ∃u≥t,Visit m b s t u := by
  obtain ⟨v,h⟩ := Siren.complete (m:=t) (Queue.ready (program m) (input b s)) e
  exact ⟨v,(Siren.sound (Queue.ready _ _) h).1,h⟩

theorem row (v : Visit m b s t u) :
    frame (seed m b s) u=(panel m).deck (3*t) (line (program m) (input b s) t) := by
  have h : (CTS.initial (program m) (input b s)).phase=Queue.phase (program m) 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  rw [Visit,seed,Queue.encoded] at v
  have g := (Siren.Retry.elapsed h v).1
  rw [Nat.zero_add] at g
  rw [seed,Queue.encoded]
  exact g

theorem sampled (v : Visit m b s t u) :
    sample m b s t u=true ↔ (line (program m) (input b s) t).head?=some true := by
  change frame (seed m b s) (u+(panel m).P*Queue.skip (3*t) false)
    ((panel m).tap (3*t+1))=true ↔ _
  rw [Ruler.add,row v,Queue.Panel.deck,←Queue.Panel.after,Queue.Panel.clock,Queue.Lamp.head]

theorem head {a : Bool} (h : (line (program m) (input b s) t).head?=some a) :
    Reads m b s t a := by
  refine ⟨real (fun e => by rw [e] at h;contradiction),fun v g => ?_⟩
  rw [Bool.eq_iff_iff,sampled g,h]
  simp

theorem offset {p : CTS.Program} {w : Word} {t i : Nat} {a : Bool}
    (h : (line p w t)[i]?=some a) : (line p w (t+i)).head?=some a := by
  induction i generalizing t with
  | zero =>
    rw [Nat.add_zero]
    cases e : line p w t <;> rw [e] at h <;> exact h
  | succ i ih =>
    rw [show t+(i+1)=t+1+i by omega]
    apply ih
    rw [tick]
    cases e : line p w t with
    | nil => simp [e] at h
    | cons c u =>
      rw [e,List.getElem?_cons_succ] at h
      have l : i<u.length := (List.getElem?_eq_some_iff.mp h).choose
      cases c <;> simp [takeOne,List.getElem?_append_left l,h]

theorem atIndex {i : Nat} {a : Bool}
    (h : (line (program m) (input b s) t)[i]?=some a) : Reads m b s (t+i) a :=
  head (offset h)

end Motion

end Rule30.CyclicScan.Coupled
