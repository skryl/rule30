import Rule30.PentaPathReader

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

open Pulse (input source tick)
variable (q : Two.CM.Table) (s : Two.CM.State)

/-- Literal five-appendant header and input between two zero backgrounds. -/
def installation := seed source source (input q s)

def scan (j : Nat) := query source source (input q s) (trace (installation q s)) (tick j)

theorem address (j : Nat) :
    scan q s j=capture source source (input q s) (tick j) :=
  fromLog source (Pulse.live q s) _

theorem visits (j : Nat) :
    logs (scan q s j) ∧
    trace (installation q s) (scan q s j)=Pulse.read source q s j := by
  rw [address]
  exact authentic ..

theorem later (j : Nat) : scan q s j<scan q s (j+1) := by
  rw [address,address]
  exact ordered _ _ _ (Pulse.tick_grows j) _ _

theorem detects (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃j, cut≤j ∧ service j ∧ trace (installation q s) (scan q s j)=true) ↔
      Two.CM.Terminates q s := by
  simp only [(visits q s _).2]
  exact Pulse.observe_retry source q s service available cut

theorem persistent :
    (∃i,∀j,i≤j → trace (installation q s) (scan q s j)=true) ↔ Two.CM.Terminates q s := by
  simp only [(visits q s _).2]
  exact Pulse.observe_permanent source q s

/-- Both values occur arbitrarily late on the same logged path,
regardless of halting. The selector is essential. -/
theorem decoys (cut : Nat) (b : Bool) :
    ∃t,cut<t ∧ logs t ∧ trace (installation q s) t=b := by
  let w := input q s
  have h (j : Nat) : j≤photo source source w (tick j) b := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.lt_of_le_of_lt ih (ordered _ _ _ (Pulse.tick_grows j) _ _)
  exact ⟨_,h (cut+1),(inside ..).1,both ..⟩

/-- Replacing the actual decision samples with the choices made by
the external scheduler produces precisely the same halting test. -/
theorem noVisitsRequired :
    (∃j,selectAt source (input q s) (tick j) (dry source source (input q s) (tick j))=true) ↔
      Two.CM.Terminates q s := by
  apply Iff.trans _ (Pulse.observe source q s)
  apply exists_congr
  intro j
  rw [matchClock source (Pulse.live q s),selected]
  exact Iff.rfl

end Rule30.Penta.Path
