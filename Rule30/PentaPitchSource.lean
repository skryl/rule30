import Rule30.PentaPitchActual

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}
variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

open DoubleRelay.Bobbin

def fixed := alphabet Universal.size
def dummy : Token (Fin Universal.size) := .base (.answer Universal.entry false)

def signal (p : Two.CM.Table) (σ : Two.CM.State) :=
  flag Universal.program fixed dummy
    (play Universal.program fixed dummy (Triad.instanceFor p σ))

/-- One external, masked time dilation. The statement does not supply
that line as an unassisted Rule 30 orbit or fix a laboratory site. -/
theorem universal (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃j,signal p σ j=true) ↔ Two.CM.Terminates p σ :=
  (detects (actual Universal.program fixed dummy (Triad.instanceFor p σ))).trans
    (Triad.universal p σ)

theorem recurrent (p : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃j,n≤j ∧ signal p σ j=true) ↔ Two.CM.Terminates p σ :=
  (repeats (actual Universal.program fixed dummy (Triad.instanceFor p σ))).trans
    (universal p σ)


end Rule30.Penta.Pitch
