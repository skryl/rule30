import Rule30.CouplerStripeSwitchArrivalAtlas

/-! Exhaust the 153 windows crossing each possible leading
patch. Only the last window has a recognized command and operand. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 7000000
def literal (p : Bool × Bool) (d : Bool) : Nat :=
  if d then
    if p.1 then (if p.2 then 783 else 2626)
    else (if p.2 then 5125 else 3177)
  else
    if p.1 then (if p.2 then 6215 else 618)
    else (if p.2 then 3468 else 3072)

theorem recognize (p : Bool × Bool) (d : Bool) (r : Fin 153) :
    token (slot p d r.val)=decide (r.val=152) := by
  cases p
  decide +revert +kernel

theorem marker (p : Bool × Bool) (d : Bool) : slot p d 152=literal p d := by
  cases p
  decide +revert +kernel

end Rule30.WriteChain.Switch.Arrival
