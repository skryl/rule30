import Rule30.WatchHeadCanalSluicePhase
import Rule30.WatchHeadCanalSluiceFront

/-! The receiver and its release deadline depend only on input
length. Earlier launches have longer autonomous journeys. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open ForwardLoom.Scale (detector)
open ForwardLoom.Weave (score)

def gate (m : Nat) : ForwardLoom.Escort.Gate where
  work := [some (Flare.Focus.sense origin 0)]
  limit := 0
  ref := origin
  address := 0
  age := budget m

def station (m : Nat) : ForwardLoom.Balance.Station where
  toGate := gate m
  reserve := (gate m).ticks
  fits := Nat.le_refl _

def time (xs : Word) := origin.P*age xs
def travel (xs : Word) := (station xs.length).ticks-time xs
def mouth (xs : Word) := (station xs.length).point+↑(travel xs)
def ray (xs : Word) := mouth xs-↑(time xs)
def residual (m : Nat) := ForwardLoom.Scale.stop (station m).tape (station m).threshold+1224
def report (m : Nat) := (station m).ticks+residual m

variable (m : Nat) (xs ys : Word)

theorem threshold (b : Bool) :
    score (station m).tape b=(station m).threshold+b.toNat := by
  rw [(station m).value]
  change (gate m).ticks+score [some (Flare.Focus.sense origin 0)]
      (b==Flare.Focus.sense origin 0)=0+(gate m).ticks+b.toNat
  rw [Nat.zero_add]
  cases Flare.Focus.sense origin 0 <;> cases b <;> rfl

theorem chronological : 0<time xs ∧ time xs<(station xs.length).ticks :=
  ⟨Nat.mul_pos origin.positive (window xs).1,Nat.mul_lt_mul_of_pos_left
    (window xs).2 origin.positive⟩

theorem arrives : time xs+travel xs=(station xs.length).ticks := by
  have := chronological xs
  unfold travel
  omega

theorem protection : 0<travel xs ∧ ↑(travel xs)<mouth xs ∧
    (station xs.length).ray+↑(time xs)=mouth xs-2*↑(travel xs) ∧
    (station xs.length).ray≤ray xs := by
  have p : 0<(station xs.length).point := by
    have f := (station xs.length).far
    unfold ForwardLoom.Balance.Station.point ForwardLoom.Scale.pin
    omega
  have h := chronological xs
  have a := arrives xs
  unfold ray mouth ForwardLoom.Balance.Station.ray
  omega

theorem firstTime (l : xs.length=ys.length) (e : time xs=time ys) : xs=ys :=
  distinct xs ys l (Nat.eq_of_mul_eq_mul_left origin.positive e)

theorem firstSite (l : xs.length=ys.length) (e : mouth xs=mouth ys) : xs=ys := by
  have a := arrives xs
  have b := arrives ys
  unfold mouth at e
  rw [l] at e a
  exact firstTime xs ys l (by omega)

theorem release {x : Row} (h : ForwardLoom.Balance.Setup x (station m).tape (station m).threshold)
    (t : Nat) : detector.fires (run x t) ↔ t=residual m ∧ x (station m).point=true := by
  have z := h.late rfl (by rw [threshold];omega) t
  rw [←ForwardLoom.Balance.Station.point,threshold] at z
  rw [z,residual]
  cases x (station m).point <;> simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
