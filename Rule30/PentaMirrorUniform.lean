import Rule30.PentaMirrorFixed

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate sparse)
open Toll.Station (machine cable lifted uniform initialMask)
open Rule30.HiddenTile.Holly.Home (period)
variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem valid : Good cable.D cable.N :=
  codeGood Pitch.fixed

def data := initialMask cable.D (lifted p σ)
def limit := period*(cable.D*(2*(machine p σ).N))

theorem finite (i : Nat) (l : limit p σ≤i) : data p σ i=false :=
  maskLimit cable.pos (Toll.Station.finite p σ) l

def init : Pair := (uniform,preload cable.D cable.N (data p σ))

def evolve : Nat → Pair
  | 0 => init p σ
  | t+1 => advancePair (evolve t)

def showRow (t : Nat) := (evolve p σ t).1

theorem laneAt (t : Nat) :
    (evolve p σ t).2=loaded cable.D cable.N (data p σ) (feed (showRow p σ)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [loaded,←ih]
    rfl

theorem returnAt (t : Nat) :
    (evolve p σ t).2.west 0=(cable.voltage (showRow p σ) t || data p σ t) := by
  rw [laneAt]
  exact preloadAt cable valid _ _ _

theorem rule (t : Nat) (i : Int) :
    showRow p σ (t+1) i=(step (showRow p σ t) i ||
      (decide (i= -1) && (cable.voltage (showRow p σ) (t+1) || data p σ (t+1)))) := by
  rw [←returnAt]
  rfl


end Rule30.Penta.Mirror
