import Rule30.WatchHeadCanalTwo

/-! A four-tick moving return through five adjacent sites forces
a two-tick return at the second. Thirteen sites suffice to check
the implication with no assumptions on either infinite tail. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
open Fast (Clock)
open Ruler (frame)
open Packet
open Rule30.Plan.Packed (pack pack_bit pack_lt)

set_option maxHeartbeats 7000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem check :
    ∀ a : Fin 64, ∀ b : Fin 128, let z := 128*a.val+b.val
    (∀ i : Fin 5, (evolve z 4).testBit i.val=z.testBit i.val) →
      (evolve z 2).testBit 1=z.testBit 1 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
