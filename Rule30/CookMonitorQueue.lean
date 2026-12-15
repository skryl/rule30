import Rule30.CookMonitorSearch
import Rule30.CompassBellSignal

/-!
Applications to the installed encoders. A different initial control
state is allowed for each input. Bell even has a common list across
programs. A fixed physical site or a cursor of unbounded displacement
from the moving origin need not be a monitor of this kind.
-/

namespace Rule30.Cook.Monitor
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Plan (Target)
open CTS (Program)
open Ruler (frame)

variable {n : Nat} (δ : Control n)

theorem queue (p : Program) : ∃ L : List (Start n), L.length≤n ∧
    ∀ w q, decides (test δ (Queue.panel p).e.seed L (Queue.stamp p w,q))
      (fires δ ((Queue.code p).row w) q) := by
  obtain ⟨L,b,d⟩ := total δ (Queue.panel p).e.seed
  refine ⟨L,b,fun w q => ?_⟩
  rw [Queue.encoded,Queue.prepared]
  exact d (Queue.stamp p w,q)

theorem ring : ∃ L : List (Start n), L.length≤n ∧
    ∀ w q, decides (test δ HeadPilot.seed L (32*Ring.launch 0 w+1,q))
      (fires δ (Ring.code.row w) q) := by
  obtain ⟨L,b,d⟩ := total δ HeadPilot.seed
  refine ⟨L,b,fun w q => ?_⟩
  rw [Ring.encoded,Ring.row,HeadPilot.live]
  exact d (32*Ring.launch 0 w+1,q)

def start (p : Target) (w : Word) := 32*Bell.launch p (Bell.program p) 0 w+1

theorem bell : ∃ L : List (Start n), L.length≤n ∧
    ∀ p w q, decides (test δ HeadPilot.seed L (start p w,q))
      (fires δ (Bell.input p w) q) := by
  obtain ⟨L,b,d⟩ := total δ HeadPilot.seed
  refine ⟨L,b,fun p w q => ?_⟩
  rw [Bell.input,Bell.install,Bell.encoded,Bell.row,HeadPilot.live]
  exact d (start p w,q)

theorem marked (init : Target → Word → Fin n)
    (ok : ∀ p w, fires δ (Bell.input p w) (init p w) ↔
        Halts CTS.next p.marked (CTS.initial p.prog w)) :
    ∃ L : List (Start n), L.length≤n ∧ ∀ p w,
      decides (test δ HeadPilot.seed L (start p w,init p w))
        (Halts CTS.next p.marked (CTS.initial p.prog w)) := by
  obtain ⟨L,b,d⟩ := bell δ
  exact ⟨L,b,fun p w => by rw [←ok];exact d p w (init p w)⟩

end Rule30.Cook.Monitor
