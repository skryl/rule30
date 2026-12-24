import Rule30.CouplerStripeSwitchRegisterToken

/-! Even a complete scan of the idle exterior in time and
space never yields one of the four twelve-cell command words. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
open Plan.Packed (pack)

theorem all (j : Fin 980) : token (strip j.val)=false := by
  decide +revert +kernel

theorem safe (t : Nat) (j : Int) :
    token (pack (fun i => right background t (j+↑i)) 12)=false := by
  let k := ((j+562*↑t)%980).toNat
  have a : pack (fun i => right background t (j+↑i)) 12=strip k := by
    apply Arrival.encode
    intro i _
    rw [right,Arrival.motion]
    apply sameBase
    unfold k
    omega
  rw [a]
  exact all ⟨k,by unfold k;omega⟩

theorem clear (w : Nat) (m : Row) (t : Nat) : ¬hit (idle w m) t := by
  have a : read (idle w m) t=read background t := by
    apply Arrival.encode
    intro i _
    exact (untouched m w).after t _ (by omega)
  unfold hit
  rw [a,read,safe]
  decide

end Rule30.WriteChain.Switch.Register
