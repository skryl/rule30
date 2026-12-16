import Rule30.PentaMirrorDriftEcho
import Rule30.PentaMirrorScreen

/-! Three Rule 30 rows and a westbound shift. The marker is
unmodified. The data row sees one local OR at each high report and
the computing row sees one local OR on each return or preload. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096


open Toll.Station (cable uniform)
open Toll (plate sparse)

abbrev Board := Row × State

def tick (w : Nat → Nat) (p : Nat → Color) (z : Board) : Board :=
  let y := update w p z.2 (z.1 (-1))
  (fun i => step z.1 i || (decide (i= -1) && y.west 0),y)

theorem accepts (u : Toll.Station.Line) (g : Good u.D u.N)
    (a : Bits) (X : Nat → Row) (t : Nat) :
    (line u.D u.N true a (feed X) t).west 0=(u.voltage X t || a t) := by
  apply Bool.eq_iff_iff.mpr
  rw [exact g,←Mirror.pin u g,Bool.or_eq_true,Mirror.returned g]
  simp only [true_and,or_comm]

variable (p : Two.CM.Table) (σ : Two.CM.State)

def startBoard : Board := (uniform,freshLine cable.D cable.N true (data p σ))

def execute : Nat → Board
  | 0 => startBoard p σ
  | t+1 => tick (Roll.size cable.D cable.N) (Roll.panel cable.D cable.N) (execute t)

def film (t : Nat) := (execute p σ t).1

theorem first : film p σ 0=uniform := by rw [film,execute,startBoard]

theorem same (t : Nat) :
    (execute p σ t).2=line cable.D cable.N true (data p σ) (feed (film p σ)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [line,←ih];rfl

theorem marker (t : Nat) :
    (execute p σ t).2.strip=Roll.pack cable.D cable.N (run (Roll.seed true) t) := by
  rw [same,markerRow valid]

def outgoing (t : Nat) := (execute p σ t).2.east

theorem eastRow (t : Nat) : outgoing p σ t=travel (feed (film p σ)) t := by
  rw [outgoing,same,dataRow]

theorem reportGate (t : Nat) (i : Int) :
    gate (outgoing p σ t) i=true ↔ ∃ k : Nat,t=send k ∧ i= -(↑(k%2):Int) := by
  rw [eastRow,punctual]

theorem written (t : Nat) (i : Int) :
    inject (outgoing p σ t) (film p σ t (-1)) i≠outgoing p σ t i ↔
      film p σ t (-1)=true ∧ ∃ k : Nat,t=send k ∧ i= -(↑(k%2):Int) := by
  rw [eastRow]
  exact change (feed (film p σ)) t i

theorem panelRead (k : Nat) :
    let t := date cable.D cable.N k
    let i := place cable.D cable.N k
    (outgoing p σ t i ^^ bias (Roll.panel cable.D cable.N) i)=film p σ (send k) (-1) := by
  dsimp only
  rw [eastRow]
  exact selected valid (feed (film p σ)) k

theorem rule (t : Nat) (i : Int) :
    film p σ (t+1) i=(step (film p σ t) i ||
      (decide (i= -1) && (cable.voltage (film p σ) (t+1) || data p σ (t+1)))) := by
  rw [←accepts cable valid,←same]
  rfl

theorem changed (t : Nat) (i : Int) :
    film p σ (t+1) i≠step (film p σ t) i ↔
      i= -1 ∧ (execute p σ (t+1)).2.west 0=true := by
  rw [same,accepts cable valid]
  exact Toll.Station.changed p σ (film p σ) (first p σ) (rule p σ) t i

theorem alarm :
    (∀t,sparse (film p σ) t ↔ plate.fires (film p σ t)) ∧
    ((∃t,plate.fires (film p σ t)) ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (film p σ) t) ↔ Two.CM.Terminates p σ) :=
  Toll.Station.coupled p σ (film p σ) (first p σ) (rule p σ)

end Rule30.Penta.Mirror.Drift
