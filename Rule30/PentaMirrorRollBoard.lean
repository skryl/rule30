import Rule30.PentaMirrorRollEcho
import Rule30.PentaMirrorScreen

/-! One fixed installation, one ordinary marker orbit and three
auxiliary data bits per site. The data lines and OR remain external
to the two Rule 30 evolutions. -/
namespace Rule30.Penta.Mirror.Roll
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

def startBoard : Board := (uniform,fresh cable.D cable.N true (data p σ))

def execute : Nat → Board
  | 0 => startBoard p σ
  | t+1 => tick (size cable.D cable.N) (panel cable.D cable.N) (execute t)

def film (t : Nat) := (execute p σ t).1

theorem first : film p σ 0=uniform := by rw [film,execute,startBoard]

theorem same (t : Nat) :
    (execute p σ t).2=line cable.D cable.N true (data p σ) (feed (film p σ)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [line,←ih];rfl

theorem marker (t : Nat) :
    (execute p σ t).2.strip=pack cable.D cable.N (run (seed true) t) := by
  rw [same,ordinary valid]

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

end Rule30.Penta.Mirror.Roll
