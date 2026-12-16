import Rule30.PentaTollStationCommon

/-! One row and one cable common to the fixed interpreter.
Only a finite preload, vanishing on the first slot and from
slot 2N onwards, varies with the instance. The detector is
tested continuously on the Rule 30 component. -/
namespace Rule30.Penta.Toll.Station
open DoubleRelay.Bobbin
set_option Elab.async false

variable (p : Two.CM.Table) (σ : Two.CM.State) (m : Film)
  (row : m 0=uniform)
  (update : ∀t i,m (t+1) i=(step (m t) i ||
    (decide (i= -1) && (cable.voltage m (t+1) || initialMask cable.D (lifted p σ) (t+1)))))

include row update

theorem driven : Driven (machine p σ) m := ⟨row.trans (stock p σ).symm,update⟩

theorem coupled :
    (∀t,sparse m t ↔ plate.fires (m t)) ∧
    ((∃t,plate.fires (m t)) ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse m t) ↔ Two.CM.Terminates p σ) :=
  let g := driven p σ m row update
  ⟨g.agreement,g.accepted.trans (Pitch.universal p σ),g.later.trans (Pitch.universal p σ)⟩

theorem changed (t : Nat) (i : Int) :
    m (t+1) i≠step (m t) i ↔ i= -1 ∧
      (cable.voltage m (t+1) || initialMask cable.D (lifted p σ) (t+1))=true :=
  (driven p σ m row update).changed t i

end Rule30.Penta.Toll.Station
