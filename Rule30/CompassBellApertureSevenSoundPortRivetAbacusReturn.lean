import Rule30.CompassBellApertureSevenSoundPortRivetAbacusBoard

/-! The right-moving suffix beginning at the first data pin
returns after 512 ticks. Five sites farther west the period
doubles. The two sum selectors are single cells there. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Tally (Data)

def bits (p : Data) := Tally.lane p >>> 10
def extra (p : Data) := Tally.lane p >>> 5

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem returns : ∀a b : Bool,
    evolve (bits (a,b)) 512=bits (a,b) ∧
    evolve (extra (a,b)) 1024=extra (a,b) := by decide +kernel

theorem frontTable : ∀a b : Bool, ∀r : Fin 7,
    let z := evolve (bits (a,b)) (offset r.val)
    z.testBit 0=(!a) ∧ z.testBit 6=b ∧ z.testBit 18=true ∧ z.testBit 19=false :=
  by decide +kernel

theorem sumTable : ∀a b : Bool,
    let z := evolve (extra (a,b)) 67
    z.testBit 3=noneHigh (a,b) ∧ z.testBit 4=bothHigh (a,b) ∧
      z.testBit 23=true ∧ z.testBit 24=false := by decide +kernel

theorem flagTable : ∀u : Bool,evolve (flag u) 8=flag u ∧
    (evolve (flag u) 2).testBit 0=false ∧ (evolve (flag u) 2).testBit 2=false ∧
    (evolve (flag u) 3).testBit 0=(!u) ∧ (evolve (flag u) 3).testBit 2=u ∧
    (evolve (flag u) 3).testBit 4=u ∧ (evolve (flag u) 3).testBit 6=false :=
  by decide +kernel

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
