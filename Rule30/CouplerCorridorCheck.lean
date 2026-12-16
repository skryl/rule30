import Rule30.CouplerCorridorTest

/-! The complete projections onto both terminal windows. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

theorem high : clean true 20=true := by decide +kernel
theorem low : clean false 35=true := by decide +kernel

theorem begins : (chart false 4).all (fun z => z%512==120)=true := by decide +kernel
theorem blocked : (chart false 13).all (fun z => z.testBit 9)=true ∧
    (chart false 24).all (fun z => z.testBit 9)=true := by decide +kernel
theorem double : (chart false 35).all
    (fun z => !z.testBit 9 && !z.testBit 10)=true := by decide +kernel

theorem secured : (chart true 20).all (fun z =>
    z%2^23==word bit (ph 20) 23 && (shield 10).testBit (z/2^23))=true := by decide +kernel

end Rule30.Coupler.Corridor.Terminal
