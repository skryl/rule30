import Rule30.QueueVetoDeliveryEncode

/-! Every ordinary tick is checked from initialization. Releasing the
actual later packet is equivalent both to seeing a source mark and to
the period-13 heartbeat failing at the fixed station. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag source)
open CopperGuard.Two (hitAt)
open Repetition (Failed)
open Watched (alarm)

def due (b : Bool) (n : Nat) := (last b n).atWire+(72+129*links b n)

variable (n : Nat)

theorem report : Watched.Control.First (row false n) (due false n) := by
  have e := (Copper.announce (last false n).panel
    (Copper.clean (last false n).panel.1 (Nat.lt_succ_self _))
    (last false n).output).1
  rw [installed]
  exact ⟨(hitAt ..).mpr e.1,fun t l a => e.2 t l ((hitAt ..).mp a)⟩

theorem never (t : Nat) : ¬alarm.fires (run (row true n) t) := by
  rw [installed,start,hitAt]
  have g := (last true n).panel
  by_cases l : t<(last true n).atWire
  · obtain ⟨_,_,_,p⟩ := Copper.clean g.1 (n:=links true n) (Nat.lt_succ_self _)
    exact p t l
  rw [show t=(last true n).atWire+(t-(last true n).atWire) by omega,run_add]
  exact (g.block (last true n).output).1 _ _

theorem decision (b : Bool) :
    alarm.eventually (row b n) ↔ Halts CTS.next tag.marked (Copper.GuardRetry.start b) := by
  rw [Copper.GuardRetry.marked]
  cases b
  · exact iff_of_true ⟨_,(report n).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => never n t h) (by decide)

theorem heartbeat (b : Bool) :
    Failed (run (row b n)) 0 ↔ Halts CTS.next tag.marked (Copper.GuardRetry.start b) := by
  have g := (last b n).panel
  rw [Copper.GuardRetry.marked,installed,start,Copper.centered,shift,
    Copper.inTime g (Copper.clean g.1 (n:=links b n) (Nat.lt_succ_self _)),(last b n).output]
  change value (!b) false=false ↔ b=false
  cases b <;> decide

theorem siren (b : Bool) :
    alarm.eventually (row b n) ↔ ∃i,Siren.Burst (current b i).tape := by
  rw [decision,Copper.GuardRetry.start,Siren.detects]
  simp only [Siren.test]
  rfl

theorem order (b : Bool) (j : Nat) (l : j≤n) :
    (trial b j).atWire+72<(last b n).t :=
  Nat.lt_trans (openTime b j)
    (by rw [(wired b n).scheduled];exact ordered b _ _ (by change early j+1<late n;unfold early late;omega))

theorem noPremature (b : Bool) (t : Nat) (l : t<due b n) :
    ¬alarm.fires (run (row b n) t) := by
  cases b
  · exact (report n).2 t l
  exact never n t

end Rule30.QueueVeto.Delivery
