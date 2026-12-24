import Rule30.CouplerStripeDockPacked

/-! A short check for a concrete loaded receiver with one
downstream decrement. The incoming rank remains unbounded. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 3000000

theorem compact : Period (true,false) 0 1024 := by
  refine short_period (by decide) ?_
  rw [show initial (true,false) 0=0x22d45c6 by decide +kernel]
  decide +kernel

end Rule30.WriteChain.Dock
