import Rule30.QueueVetoConvoyEncode

/-! Equivalence at one fixed detector from initialization, with
a productive negative input that remains quiet forever. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
open CopperGuard.Two (hitAt)
open Repetition (Failed)
open Watched (alarm)

def due (b : Bool) (n : Nat) := (last b n).atWire+(72+129*links b n)

variable (n : Nat)

theorem finalPair (b : Bool) : (last b n).a=(!b) ∧ (last b n).b=b := by
  have e := measured b n (n+1) (by omega)
  rw [control,decide_eq_false (by omega),Bool.or_false] at e
  exact e

theorem released (b : Bool) :
    run (last b n).seed (last b n).atWire ((last b n).station+31)=b := by
  rw [(last b n).output,(finalPair n b).1,(finalPair n b).2]
  cases b <;> rfl

theorem report : Watched.Control.First (row false n) (due false n) := by
  have e := (Copper.announce (last false n).panel
    (Copper.clean (last false n).panel.1 (Nat.lt_succ_self _))
    (released n false)).1
  rw [installed]
  exact ⟨(hitAt ..).mpr e.1,fun t l a => e.2 t l ((hitAt ..).mp a)⟩

theorem never (t : Nat) : ¬alarm.fires (run (row true n) t) := by
  rw [installed,mount,hitAt]
  have g := (last true n).panel
  by_cases l : t<(last true n).atWire
  · obtain ⟨_,_,_,p⟩ := Copper.clean g.1 (n:=links true n) (Nat.lt_succ_self _)
    exact p t l
  rw [show t=(last true n).atWire+(t-(last true n).atWire) by omega,run_add]
  exact (g.block (released n true)).1 _ _

theorem decision (b : Bool) :
    alarm.eventually (row b n) ↔ Halts CTS.next tag.marked (start b n) := by
  rw [marked]
  cases b
  · exact iff_of_true ⟨_,(report n).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => never n t h) (by decide)

theorem heartbeat (b : Bool) :
    Failed (run (row b n)) 0 ↔ Halts CTS.next tag.marked (start b n) := by
  have g := (last b n).panel
  rw [marked,installed,mount,Copper.centered,shift,
    Copper.inTime g (Copper.clean g.1 (n:=links b n) (Nat.lt_succ_self _)),released]

theorem siren (b : Bool) :
    alarm.eventually (row b n) ↔ ∃i,Siren.Burst (current b n i).tape := by
  rw [decision,start,Siren.detects]
  simp only [Siren.test]
  rfl

theorem noPremature (b : Bool) (t : Nat) (l : t<due b n) :
    ¬alarm.fires (run (row b n) t) := by
  cases b
  · exact (report n).2 t l
  exact never n t


end Rule30.QueueVeto.Convoy
