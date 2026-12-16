import Rule30.PentaPitchMachine
import Rule30.PentaPitchWireChime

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
variable {X : Wire.Film}

open DoubleRelay.Bobbin

def probe (c : Code Q) (s : Two.Config Q) (a : Machine) :=
  Wire.Train.Coil.high (width c.size) (start c s).length a.2

def monitor (q : Two.CM.Table) (σ : Two.CM.State) (t : Nat) :=
  let s := Triad.instanceFor q σ
  probe fixed s (loop Universal.program fixed dummy s t)

theorem equality (q : Two.CM.Table) (σ : Two.CM.State) :
    monitor q σ=Wire.Train.Coil.board q σ := by
  funext t
  unfold monitor
  dsimp only
  rw [system _ _ _ _ Wire.Train.Coil.large]
  rfl

/-- One stationary, instantaneous test on the auxiliary line of
the joint machine. Removing this line remains open. -/
theorem instantaneous (q : Two.CM.Table) (σ : Two.CM.State) :
    (∃t,monitor q σ t=true) ↔ Two.CM.Terminates q σ := by
  rw [equality,Wire.Train.Coil.universal]

theorem sustained (q : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃t,n≤t ∧ monitor q σ t=true) ↔ Two.CM.Terminates q σ := by
  rw [equality,Wire.Train.Coil.repeated]


end Rule30.Penta.Pitch
