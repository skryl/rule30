import Rule30.CouplerStripeSwitchArrivalAtlas

/-! An exhaustive check of the 152 windows crossing the leading
patch. The only accepted one is the final window. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
def literal (p : Bool × Bool) :=
  if p.1 then (if p.2 then 391 else 1313)
  else (if p.2 then 514 else 1588)

theorem recognize (p : Bool × Bool) (r : Fin 152) :
    token (slot p r.val)=decide (r.val=151) := by
  cases p
  decide +revert +kernel

theorem marker (p : Bool × Bool) : slot p 151=literal p := by
  cases p
  decide +revert +kernel

end Rule30.WriteChain.Switch.Arrival
