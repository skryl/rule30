import Rule30.DoubleRelayBobbinTrackLatchRules
import Rule30.DoubleRelayBobbinTrackLatchContact
import Rule30.DoubleRelayBobbinTrackLatchReader

/-! Two choice-free input encodings carry the same halting predicate.
The moving Queue tests a singleton tape. The quiet reader samples
one moving cell per command and looks for three spaced highs. Both
use an external command reader. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

structure Emitter (P v : Word) (H : Prop) : Prop where
  ongoing : ∀j,(iterateSource CTS.next (initial P v) j).tape≠[]
  singleton : (∃k,(machine P).state (false,v) k=(false,[false])) ↔ H
  explicit : (∃j,Triple (initial P v) j) ↔ H
  stable : H → ∃j,∀i,iterateSource CTS.next (initial P v) (j+40*i)=seed P ∧
    Triple (initial P v) (j+40*i)
  moving : (∃n,Sensor.visible P v n) ↔ H
  recurring : (∃n,∀j,Sensor.visible P v (n+j) ↔ j%40=0) ↔ H
  repeated : ∀k,(∃n t,k≤n ∧ n≤t ∧ Sensor.event P v n t) ↔ H
  arrival : (∃t,∀ (retry : Nat → Nat) i,
    (read P v retry (t+i)=true ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34) ∧
    (Alarm (read P v retry) (t+i) ↔ i%40=0)) ↔ H
  missed : ∀ (retry : Nat → Nat) (keep : Nat → Bool),Fair keep → ∀n,
    (∃j,n≤j ∧ Alarm (report (read P v retry) keep) j) ↔ H
  no_false : ∀ (retry : Nat → Nat) (keep : Nat → Bool) j,
    Alarm (report (read P v retry) keep) j → H

variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem emitter (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {w : List α} (hw : w≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    {H : Prop} (e : Halts (Track.step c) (·=[]) w ↔ H) :
    Emitter (strip a c) (input a c w) H := by
  have unit := (unit_iff a c ne hw safe).trans e
  exact ⟨nonempty a c w,(singleton_iff a c ne hw safe).trans e,
    (occurs _ (false,input a c w) (input_nonempty a c w)).trans unit,
    fun h => periodic _ _ (unit.mpr h),
    (Sensor.exact_iff a c ne hw safe).trans e,(Sensor.recurring a c ne hw safe).trans e,
    fun k => (Sensor.retry a c ne hw safe k).trans e,
    (exact_train a c ne hw safe).trans e,
    fun retry keep h k => (detected a c ne hw safe retry keep h k).trans e,
    fun retry keep j h => e.mp (sound_report a c ne hw safe retry keep j h)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch
