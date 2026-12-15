import Rule30.ForwardLoomTollPort

/-! Separate one-bit vetoes at the variable input date and
at the common output date. -/
namespace Rule30.ForwardLoom.Toll.Port
open HiddenTile

variable (p : Port)

def later := Alder.change p.physical p.join (Sieve.Gate.pin p.vs.length-p.site)

theorem canceled : Elm.Output (Alder.change p.base p.t p.r.tap) p.date
    (Sieve.Gate.value p.vs (!p.sample)) := by
  obtain ⟨w,b⟩ := p.pass p.ready.flip
  have z := w.sent p.room
  rw [b,Mast.flip,if_pos rfl] at z
  rw [Elm.Output,date,Sieve.Gate.date,join,Nat.add_assoc,Alder.change,
    if_neg (by omega),Nat.add_sub_cancel_left,run_add _ p.r.wait]
  exact z

theorem flipped : p.edit=Elm.look (Alder.change p.base p.t p.r.tap) p.date := by
  funext u
  rw [edit,physical,point,show p.r.tap-p.site= -p.site+p.r.tap by omega,Mirror.changed]
  rfl

theorem intervention : Mirror.Report p.edit p.date (Sieve.Gate.value p.vs (!p.sample)) := by
  have e := p.interval
  rw [p.flipped]
  exact Mirror.report e.2.2 (p.output.modified p.canceled (by omega) (by have := p.positive;omega))

theorem transferred : p.edit p.join (Sieve.Gate.pin p.vs.length-p.site)=(!p.sample) := by
  rw [p.flipped,Elm.look,Fir.view,show Elm.site p.date+(Sieve.Gate.pin p.vs.length-p.site)=
    Sieve.Gate.pin p.vs.length by unfold site;omega,join,Alder.change,
    if_neg (by omega),Nat.add_sub_cancel_left,(p.pass p.ready.flip).2,Mast.flip,if_pos rfl]
  rfl

theorem second : Mirror.Report p.later p.date (Sieve.Gate.value p.vs (!p.sample)) := by
  have z := p.admitted.1.veto p.room
  rw [p.admitted.2] at z
  exact z

end Rule30.ForwardLoom.Toll.Port
