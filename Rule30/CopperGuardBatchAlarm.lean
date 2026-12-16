import Rule30.CopperGuardBatchEncoding

/-!
One fixed site pair at every tick of every run. The alarm is
exact for these inputs. The same first report time serves all
s+1 distinct positive delays. The quiet executions run forever.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (hit)
open Queue.Tower.Sentry.Canal.Repetition (Failed)
open CopperGuard.Two (hitAt)

variable (s n j : Nat) (h : j≤s)
include h

theorem report : Watched.Control.First (initialRow s n j false) (socket s n).due := by
  have p : Coupler.Panel _ _ := fit s n (input s n j false)
  have g := (Copper.announce p (Copper.clean p.1 (socket s n).reserved)
    (latch s n j h false)).1
  rw [installed]
  exact ⟨(hitAt ..).mpr g.1,fun i l a => g.2 i l ((hitAt ..).mp a)⟩

theorem never (t : Nat) : ¬Watched.alarm.fires (run (initialRow s n j true) t) := by
  have p : Coupler.Panel _ _ := fit s n (input s n j true)
  rw [installed,startRow,hitAt]
  by_cases l : t<(socket s n).tick
  · obtain ⟨_,_,_,a⟩ := Copper.clean p.1 (socket s n).reserved
    exact a t l
  rw [show t=(socket s n).tick+(t-(socket s n).tick) by omega,run_add]
  exact (p.block (latch s n j h true)).1 _ _

theorem silent (b : Bool) (t : Nat) (l : t<(socket s n).due) :
    ¬Watched.alarm.fires (run (initialRow s n j b) t) := by
  cases b
  · exact (report s n j h).2 t l
  exact never s n j h t

theorem exactAlarm (b : Bool) :
    Watched.alarm.eventually (initialRow s n j b) ↔
      Halts CTS.next tag.marked (start s n j b) := by
  rw [marked _ _ _ h]
  cases b
  · exact iff_of_true ⟨_,(report s n j h).1⟩ rfl
  exact iff_of_false (fun ⟨t,a⟩ => never _ _ _ h t a) (by decide)

theorem broken (b : Bool) :
    Failed (run (initialRow s n j b)) 0 ↔ Halts CTS.next tag.marked (start s n j b) := by
  have p : Coupler.Panel _ _ := fit s n (input s n j b)
  rw [marked _ _ _ h,installed,startRow,Copper.centered,Socket.station,
    Copper.inTime p (Copper.clean p.1 (socket s n).reserved),latch _ _ _ h]

theorem both (b : Bool) :
    Watched.alarm.eventually (initialRow s n j b) ↔
      ∃ i, Siren.Burst (current s n j b i).tape := by
  rw [exactAlarm _ _ _ h,start,Siren.detects]
  simp only [Siren.test]
  rfl

end Rule30.Copper.GuardBatch
