import Rule30.CompassBellCrestEarlyRun

/-!
A contiguous 010 and the simultaneous pair of high cells at
offsets −1 and 5 each first appear five ticks after the inner
request. These finite exclusions work on every waiting phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
open Queue.Flare (Band bit fixed back)
open Queue.Flare.Port (hold spark)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem missing : ∀ t : Fin 11,bit (51+39*↑t.val)=false →
    ∀ i : Fin 512,(hold t.val).testBit (4*i.val+1)=false := by
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem apart : ∀ t : Fin 11,bit (46+39*↑t.val)=true →
    ∀ i : Fin 1024,(hold t.val).testBit (2*i.val+1)=false := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem sparkBefore : ∀ t : Fin 5,∀ i : Fin 512,
    (spark t.val).testBit i.val=true →
      let f := i.val.testBit
      ¬(f 4=false ∧ f 5=true ∧ f 6=false) ∧
        ¬(bit (46+39*↑t.val)=true ∧ f 5=true) := by
  decide +kernel

theorem sparkAt : ∀ i : Fin 512,(spark 5).testBit i.val=true →
    let f := i.val.testBit
    f 4=false ∧ f 5=true ∧ f 6=false := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
