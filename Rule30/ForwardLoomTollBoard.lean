import Rule30.ForwardLoomTollClock
import Rule30.ForwardLoomTollVeto
import Rule30.ForwardLoomTollWeights

/-! Every instance of a given raw length uses one ray, one
receiver location, one transfer tick and one possible report date. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast renaming raw → header

def date (d : Nat) := Sieve.Gate.date (Sieve.order d) (clock d)
def spot (d : Nat) := Sieve.Gate.pin (Sieve.order d)-Elm.site (date d)
def ray (d : Nat) : Int := spot d-↑(clock d)+↑(cells (shots d))+957
def span (d : Nat) := (Sieve.room-(Sieve.basis d).tap (Sieve.address d+1)+ray d).toNat

variable {d : Nat} {u v : Bits}

def plan (h : Sieve.Fits d u v) (b : Bool) : Port where
  q := Sieve.offered d u v b
  k := Sieve.address d+1
  t := Sieve.time d u v
  vs := Mirror.masks u v
  room := (Mirror.matrix_eval _).2.1
  r := ⟨Sieve.Gate.pin (Sieve.order d),script d u v,delay d u v,(balance h).2⟩
  align := congrArg Sieve.Gate.pin (Sieve.count h).symm
  order := Focus.orderOf (header Sieve.program)
  speed := Sieve.speed d u v b

variable (h : Sieve.Fits d u v) (b : Bool)

def physical := (plan h b).physical
def reader := (plan h b).clock
def initialEdit := (plan h b).edit
def laterEdit := (plan h b).later

theorem atJoin : (plan h b).join=clock d := (balance h).1

theorem atDate : (plan h b).date=date d := by
  rw [Port.date,atJoin,show (plan h b).vs=Mirror.masks u v from rfl,Sieve.count h]
  rfl

theorem atSpot : Sieve.Gate.pin (plan h b).vs.length-(plan h b).site=spot d := by
  rw [Port.site,atDate,show (plan h b).vs=Mirror.masks u v from rfl,Sieve.count h]
  rfl

theorem atRay : (plan h b).ray=ray d := by
  have k := atSpot h b
  have e := atJoin h b
  have l : (plan h b).r.w.length=shots d := by dsimp only [plan];exact fits h
  rw [Port.join] at e
  rw [Port.ray,Port.point,Relay.tap,Relay.head,Relay.lower,(plan h b).align,l,ray]
  omega

theorem atPoint : (plan h b).point=ray d+↑(Sieve.time d u v) := by
  rw [←atRay h b,Port.ray,show (plan h b).t=Sieve.time d u v from rfl]
  omega

theorem atStart : (plan h b).drift=(Sieve.basis d).tap (Sieve.address d+1)-ray d := by
  have z : (plan h b).q.tap (plan h b).k=(Sieve.basis d).tap (Sieve.address d+1) :=
    Focus.location _ _ _
  rw [Port.drift,z,atRay]

theorem literal : (reader h b).Loaded Sieve.program :=
  (plan h b).loaded (Sieve.active d u v b)

theorem entry : (reader h b).E=launch 0 (Sieve.raw d u v b) := rfl

private theorem mounted (p : Port) : p.clock.x=p.physical := rfl

theorem actual : (reader h b).x=physical h b := mounted (plan h b)

theorem location : (reader h b).tap (Sieve.address d+1)=ray d :=
  (plan h b).selected.trans (atRay h b)

theorem duration : Sieve.time d u v=(reader h b).P*Sieve.age d u v := rfl

theorem sample : (plan h b).sample=b :=
  ((plan h b).received).trans (Sieve.phase h b)

theorem contact : run (physical h b) (Sieve.time d u v) (ray d+↑(Sieve.time d u v))=b := by
  rw [←atPoint h b]
  exact ((plan h b).actual).trans (sample h b)

theorem transfer : run (physical h b) (clock d) (spot d)=b := by
  rw [←atJoin h b,←atSpot h b]
  exact ((plan h b).delivered).trans (sample h b)

theorem report : Mirror.Report (run (physical h b)) (date d) (Sieve.value u v b) := by
  have z := (plan h b).response
  rw [sample,atDate] at z
  exact z

theorem call : initialEdit h b=
    Alder.change (physical h b) (Sieve.time d u v) (ray d+↑(Sieve.time d u v)) := by
  rw [initialEdit,Port.edit,atPoint]
  rfl

theorem receive : laterEdit h b=Alder.change (physical h b) (clock d) (spot d) := by
  rw [laterEdit,Port.later,atSpot,atJoin]
  rfl

theorem toggled : initialEdit h b (clock d) (spot d)=(!b) := by
  have z := (plan h b).transferred
  rw [atSpot,atJoin,sample] at z
  exact z

theorem edited :
    Mirror.Report (initialEdit h b) (date d) (Sieve.value u v (!b)) ∧
    Mirror.Report (laterEdit h b) (date d) (Sieve.value u v (!b)) := by
  have a := (plan h b).intervention
  have z := (plan h b).second
  rw [sample,atDate] at a z
  exact ⟨a,z⟩

end Rule30.ForwardLoom.Toll
