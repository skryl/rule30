import Rule30.CouplerStripeSwitchArrivalToken

/-! On the entire unmodified exterior none of the eight command
words ever occurs at the station. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
theorem safe (t : Fin 980) : token (quiet t.val)=false := by
  decide +revert +kernel

theorem absent (t : Nat) : ¬hit background t := by
  unfold hit
  rw [periodic,safe ⟨t%980,by omega⟩]
  decide

end Rule30.WriteChain.Switch.Arrival
