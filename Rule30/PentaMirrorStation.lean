import Rule30.PentaMirrorEcho
import Rule30.PentaTollStationUniversal

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate)
open Toll.Station (Driver machine)
open Rule30.HiddenTile.Holly.Home (period)
variable {Q : Type} (u : Driver Q)

def feed (X : Nat → Row) (t : Nat) := X t (-1)

theorem good : Good u.D u.N :=
  ⟨u.wide,by unfold Toll.Station.Driver.D Pitch.width;omega,Pitch.nonempty _ _⟩

theorem volts (t : Nat) :
    (lane u.D u.N (feed u.film) t).west 0=u.line.voltage u.film t := by
  apply Bool.eq_iff_iff.mpr
  rw [returned (good u),u.arrives]
  simp only [due,span,Nat.mul_assoc,Nat.add_comm u.N,feed,send,period]

abbrev Pair := Row × Lane

/-- One ordinary Rule 30 cell also receives the west bit of the
auxiliary medium. Neither time nor a schedule enters. -/
def advancePair (a : Pair) : Pair :=
  let z := tick a.2 (a.1 (-1))
  (fun i => step a.1 i || (decide (i= -1) && z.west 0), z)

def start : Pair := (u.install,initial u.D u.N)
def joint : Nat → Pair
  | 0 => start u
  | t+1 => advancePair (joint t)


theorem coupling (t : Nat) :
    joint u t=(u.film t,lane u.D u.N (feed u.film) t) := by
  induction t with
  | zero => exact Prod.ext u.initialRow.symm rfl
  | succ t ih =>
    rw [joint,ih]
    refine Prod.ext ?_ rfl
    funext i
    change (step (u.film t) i || (decide (i= -1) &&
      (lane u.D u.N (feed u.film) (t+1)).west 0))=_
    rw [volts]
    exact (u.rule t i).symm


end Rule30.Penta.Mirror
