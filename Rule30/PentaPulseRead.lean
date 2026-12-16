import Rule30.PentaPulse
import Rule30.PentaPhysical

/-! Read scheduled binary heads on one literal Rule 30 evolution.
The binary command indices are fixed before the input. This module
uses the existing moving reader to find their physical dates. -/
namespace Rule30.Penta.Pulse
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line)
open Observer (bit headDate headSite row)

variable (c : CTS.Program) (p : Two.CM.Table) (s : Two.CM.State)

def read (j : Nat) := bit c source (input p s) (tick j)

theorem physical (j : Nat) :
    read c p s j = run (row c (input p s)) (headDate c source (input p s) (tick j))
      (headSite c source (input p s) (tick j)) := rfl

theorem head (j : Nat) :
    read c p s j=true ↔ (line source (input p s) (tick j)).head?=some true :=
  Observer.actualHead c source (input p s) (tick j)

theorem observe :
    (∃ j, read c p s j=true) ↔ Two.CM.Terminates p s :=
  (exists_congr (head c p s)).trans (terminates p s)

theorem observe_retry (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃ j, cut≤j ∧ service j ∧ read c p s j=true) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (retry p s service available cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => head c p s j

theorem observe_permanent :
    (∃ i, ∀ j, i≤j → read c p s j=true) ↔ Two.CM.Terminates p s := by
  apply Iff.trans _ (permanent p s)
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,fun j q => (head c p s j).mp (h j q)⟩
  rintro ⟨i,h⟩
  exact ⟨i,fun j q => (head c p s j).mpr (h j q)⟩

theorem header :
    let e := TrackOrigin.literal source
    e.left.bits=[false] ∧ e.right.bits=[false] ∧ e.data (input p s)=
      [true,false]++input p s++Rotor.Front.Pair.Compass.Queue.data source++[true] :=
  TrackOrigin.compact _ _

end Rule30.Penta.Pulse
