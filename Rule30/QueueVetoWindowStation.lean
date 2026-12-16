import Rule30.QueueVetoWindowEncode

/-! Detection requires only the two fixed spatial sites 0 and 1.
The one-site vertical clock criterion is also exact. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192
open CopperGuard.Two (hitAt)
open Repetition (Failed)
open Watched (alarm)

def due (n k : Nat) := trigger n k+(72+129*links n k)

variable (w : Word) (k : Nat)

theorem report (q : parity w=false) : Watched.Control.First (row w k) (due w.length k) := by
  obtain ⟨g,e⟩ := response w k
  have h := (Copper.announce g
    (Copper.clean g.1 (Nat.lt_succ_self _)) (e.trans q)).1
  rw [encoded]
  exact ⟨(hitAt ..).mpr h.1,fun t l a => h.2 t l ((hitAt ..).mp a)⟩

theorem never (q : parity w=true) (t : Nat) : ¬alarm.fires (run (row w k) t) := by
  rw [encoded,mount,hitAt]
  obtain ⟨g,e⟩ := response w k
  by_cases l : t<trigger w.length k
  · obtain ⟨_,_,_,p⟩ := Copper.clean g.1 (n:=links w.length k) (Nat.lt_succ_self _)
    exact p t l
  rw [show t=trigger w.length k+(t-trigger w.length k) by omega,run_add]
  exact (g.block (e.trans q)).1 _ _

theorem decision :
    alarm.eventually (row w k) ↔ Halts CTS.next tag.marked (start w) := by
  rw [marked]
  cases q : parity w
  · exact iff_of_true ⟨_,(report w k q).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => never w k q t h) (by decide)

theorem heartbeat :
    Failed (run (row w k)) 0 ↔ Halts CTS.next tag.marked (start w) := by
  obtain ⟨g,e⟩ := response w k
  rw [marked,encoded,mount,Copper.centered,shift,
    Copper.inTime g (Copper.clean g.1 (n:=links w.length k) (Nat.lt_succ_self _)),e]

theorem siren :
    alarm.eventually (row w k) ↔ ∃i,Siren.Burst (current w i).tape := by
  rw [decision,start,Siren.detects]
  simp only [Siren.test]
  rfl

theorem noPremature (t : Nat) (l : t<due w.length k) :
    ¬alarm.fires (run (row w k) t) := by
  cases q : parity w
  · exact (report w k q).2 t l
  exact never w k q t

end Rule30.QueueVeto.Window
