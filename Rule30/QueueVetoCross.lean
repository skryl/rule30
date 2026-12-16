import Rule30.QueueVetoCompareResult
import Rule30.CouplerRankRead

/-! The same one-cell diagnostic that silences the receiver rules out
every delayed match to the genuine head. A delayed match needs only a
finite interval of the observed row, from the crossing to the header.
The hypothetical earlier row must use the same eastern background. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)

def Delayed (w : Word) (m : Nat) (x : Row) (t k : Nat) (v : Word) : Prop :=
  let c := b.clock w
  ∃ y, parse c m y k v=true ∧
    (∀ i>c.d, y i=c.x i) ∧
    ∀ i, b.pin≤i → i≤c.d → frame y (t-b.tick w) i=x i

end Board
end Rule30.QueueVeto.Compare
