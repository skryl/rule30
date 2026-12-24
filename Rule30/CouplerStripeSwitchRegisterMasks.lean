import Rule30.CouplerStripeSwitchArrivalAtlas

/-! The two eastern control bits for each of the last 84 ticks
are copied from the verified periodic packet orbit. The kernel
checks every mask bit against the actual rays, including idle. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
open Arrival (representative)

def mask (p : Bool × Bool) : Nat :=
  if p.1 then
    if p.2 then 0x9566cce600d8d8ce656c396636cd6c039998333036
    else 0x9b36e63600d8d8ce656c396636cd6c039998333036
  else if p.2 then 0x33b98d8d8cc0db0d8cc396636cd6c039998333036
    else 0xcd8cc00033980366c3958cc396cce6039998333036

def blank : Nat := 0xe5b036366665b3033b3599999966eccccc399b335b

theorem mask_at (p : Bool × Bool) (i : Fin 168) :
    (mask p).testBit i.val=
      (Arrival.later (representative p) (i.val/2%14)).testBit i.val := by
  cases p
  decide +revert +kernel

theorem blank_at (i : Fin 168) :
    blank.testBit i.val=bit (template (140+↑i.val)) (i.val/2) := by
  decide +revert +kernel

end Rule30.WriteChain.Switch.Register
