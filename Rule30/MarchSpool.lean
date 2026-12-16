import Rule30.MovingReelMarchFifoSeed
import Rule30.MarchVaultAlarm

namespace Rule30.MovingReel.March.Spool
open Drive (Command Program boot finite)
open Fifo (Gates stream slot first pair front script seed)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open QueueVeto.FuseLine (First pulse)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Vault (ear report release stored target Route)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {p : Program} {z : Row} {a b s : Bool} {i n k : Nat} {f : Gates}

/-! A bit from a queue read enters the register directly. Both polarities
use the same input and output conventions. No other cell to the east
of the pin is inspected by the proof. -/

def adapt (s : Bool) : Command :=
  if s then ⟨0x3543eb4,0x11b6,0x838002⟩ else ⟨0x3543e74,0x1196,0x838102⟩

def bare (a : Bool) := 4096*a.toNat

theorem transfer : ∀a s, Drive.Good (adapt s) (bare a) (stored (a ^^ s)) := by
  decide +kernel

end Rule30.MovingReel.March.Spool
