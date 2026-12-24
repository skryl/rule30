import Rule30.CouplerStripeWeftLaunch

/-! Three instructions and one countdown. The shorter return
proof is independent of both command addresses. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def three : Program := [(false,false),(false,false),(true,false)]

set_option maxHeartbeats 4500000 in
theorem word_three :
    literal (pack ⟨0,false⟩ three true) (cells ⟨0,false⟩ three)=0xfffdbce269 := by decide +kernel

set_option maxHeartbeats 4500000 in
theorem cycle_three : Cycle (pack ⟨0,false⟩ three true) (cells ⟨0,false⟩ three) 11 := by
  apply compact (by decide)
  rw [word_three]
  decide +kernel

set_option maxHeartbeats 4500000 in
theorem word_latch :
    literal (pack ⟨0,true⟩ [(true,true)] false) (cells ⟨0,true⟩ [(true,true)])=0x6d883ce9 :=
  by decide +kernel

set_option maxHeartbeats 4500000 in
theorem cycle_latch : Cycle (pack ⟨0,true⟩ [(true,true)] false)
    (cells ⟨0,true⟩ [(true,true)]) 11 := by
  apply compact (by decide)
  rw [word_latch]
  decide +kernel

end Rule30.WriteChain.Weft
