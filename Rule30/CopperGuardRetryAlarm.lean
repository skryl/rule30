import Rule30.CopperGuardRetryEncoding

/-!
No false positive on either run. A fixed station watches 01 on
sites 0,1 at every tick. Its heartbeat fails exactly on the branch
with a source mark, and it cannot fail before the later contact.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (hit)
open Queue.Tower.Sentry.Canal.Repetition (Failed)
open CopperGuard.Two (hitAt)
open Watched (alarm)

variable (n : Nat)
theorem report : Watched.Control.First (initialRow n false) (socket n).due := by
  have p : Coupler.Panel _ _ := fit n (input false)
  have g := (Copper.announce p (Copper.clean p.1 (socket n).reserved) (latch n false)).1
  rw [installed]
  exact ⟨(hitAt ..).mpr g.1,fun i h a => g.2 i h ((hitAt ..).mp a)⟩

theorem never (t : Nat) : ¬alarm.fires (run (initialRow n true) t) := by
  have p : Coupler.Panel _ _ := fit n (input true)
  rw [installed,startRow,hitAt]
  by_cases l : t<(socket n).tick
  · obtain ⟨_,_,_,a⟩ := Copper.clean p.1 (socket n).reserved
    exact a t l
  rw [show t=(socket n).tick+(t-(socket n).tick) by omega,run_add]
  exact (p.block (latch n true)).1 _ _

theorem silent (b : Bool) (t : Nat) (l : t<(socket n).due) :
    ¬alarm.fires (run (initialRow n b) t) := by
  cases b
  · exact (report n).2 t l
  exact never n t

theorem exactAlarm (b : Bool) :
    alarm.eventually (initialRow n b) ↔ Halts CTS.next tag.marked (start b) := by
  rw [marked]
  cases b
  · exact iff_of_true ⟨_,(report n).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => never n t h) (by decide)

theorem broken (b : Bool) :
    Failed (run (initialRow n b)) 0 ↔ Halts CTS.next tag.marked (start b) := by
  have p : Coupler.Panel _ _ := fit n (input b)
  rw [marked,installed,startRow,Copper.centered,Socket.station,
    Copper.inTime p (Copper.clean p.1 (socket n).reserved),latch]

theorem both (b : Bool) :
    alarm.eventually (initialRow n b) ↔ ∃ i, Siren.Burst (current b i).tape := by
  rw [exactAlarm,start,Siren.detects]
  simp only [Siren.test]
  rfl

end Rule30.Copper.GuardRetry
