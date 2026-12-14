import Rule30.FetchBounds

namespace Rule30.Fetch.Cert
open Packet Stride
local instance (p : Pair → Prop) [∀ d, Decidable (p d)] :
    Decidable (∀ d, p d) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h d => h d.1 d.2, fun h a b => h (a,b)⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 1024

theorem finish (f d : Pair) (s q e x y : Bool) :
    checkSteps (result f (route s d.2 q e x y)) 462 684
      (panel f d s q e x y) (steps 49 0)=true := by decide +revert +kernel

end Rule30.Fetch.Cert
