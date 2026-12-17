import Rule30.BobbinEchoTable

/-! Kernel check of the shared experiment, including the moving rank-fifteen marker. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

theorem chart :
    Valid band 24 ∧ Match band 24 (256*2^15) (band ^^^ 1) ∧
      ∀ k : Fin 6,Match band 24 (stamp k) (code k) := by decide +kernel

theorem step15 : walk band (256*2^15)=(band ^^^ 1) :=
  verified chart.1 chart.2.1

theorem snapshots (k : Fin 6) : walk band (stamp k)=code k :=
  verified chart.1 (chart.2.2 k)

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
