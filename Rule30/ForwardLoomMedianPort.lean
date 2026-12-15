import Rule30.ForwardLoomMedianPhase

/-! Common transfer after both candidate epochs. The only
incoming sample of the receiver is at the earlier one. -/
namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast renaming raw → header

def reserve (d : Nat) := Toll.period*gap d
def script (d : Nat) (u v : Bits) :=
  Toll.meter (raw d u v) ++ List.replicate (reserve d) false
def shots (d : Nat) := Toll.extent (size d)+reserve d
def horizon (d : Nat) := Toll.period*rank d true
def clock (d : Nat) := horizon d+Toll.price (shots d)
def delay (d : Nat) (u v : Bits) := clock d-time d u v true
def order (d : Nat) := (2*width d)*(2*width d)
def port (d : Nat) := Sieve.Gate.pin (order d)
def date (d : Nat) := Sieve.Gate.date (order d) (clock d)
def spot (d : Nat) := port d-Elm.site (date d)
def ray (d : Nat) : Int := spot d-↑(clock d)+↑(Toll.cells (shots d))+957
def cut (d : Nat) := ray d+Elm.site (date d)

variable {d : Nat} {u v : Bits}

theorem counts (h : Fits d u v) : (Mirror.masks u v).length=order d := by
  rw [(Mirror.two u v (h.1.trans h.2.symm)).1,h.1,order]

theorem fits (h : Fits d u v) : (script d u v).length=shots d := by
  rw [script,List.length_append,List.length_replicate,(Toll.expansion _).1,length h];rfl

theorem schedule (h : Fits d u v) :
    Toll.period*launch 0 (raw d u v)+time d u v true=horizon d := by
  rw [time,←Nat.mul_add,arrival h];rfl

theorem balance (h : Fits d u v) :
    time d u v true+delay d u v=clock d ∧
    delay d u v=Toll.price (script d u v).length+64*(script d u v).count true := by
  have z := schedule h
  have e : ∀ n,(List.replicate n false).count true=0 := by
    intro n;induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ];simp [ih]
  rw [fits h,script,List.count_append,e,Nat.add_zero,(Toll.expansion _).2,delay,clock]
  omega

theorem early (h : Fits d u v) (b : Bool) : time d u v b<clock d := by
  have z := schedule h
  have e : time d u v false=time d u v true+reserve d := times h
  unfold clock Toll.price shots
  cases b <;> omega

def plan (h : Fits d u v) : Toll.Port where
  q := offered d u v
  k := address d+1
  t := time d u v true
  vs := Mirror.masks u v
  room := (Mirror.matrix_eval _).2.1
  r := ⟨port d,script d u v,delay d u v,(balance h).2⟩
  align := congrArg Sieve.Gate.pin (counts h).symm
  order := Focus.orderOf (header program)
  speed := speed d u v

variable (h : Fits d u v)

theorem atJoin : (plan h).join=clock d := (balance h).1

theorem atDate : (plan h).date=date d := by
  rw [Toll.Port.date,atJoin,show (plan h).vs=Mirror.masks u v from rfl,counts h]
  rfl

theorem atSpot : Sieve.Gate.pin (plan h).vs.length-(plan h).site=spot d := by
  rw [Toll.Port.site,atDate,show (plan h).vs=Mirror.masks u v from rfl,counts h]
  rfl

theorem atRay : (plan h).ray=ray d := by
  have k := atSpot h
  have e := atJoin h
  have l : (plan h).r.w.length=shots d := by dsimp only [plan];exact fits h
  rw [Toll.Port.join] at e
  rw [Toll.Port.ray,Toll.Port.point,Toll.Relay.tap,Toll.Relay.head,Toll.Relay.lower,
    (plan h).align,l,ray]
  omega

theorem atPoint : (plan h).point=ray d+↑(time d u v true) := by
  rw [←atRay h,Toll.Port.ray,show (plan h).t=time d u v true from rfl]
  omega

theorem atCut : (plan h).r.tap-↑(plan h).t=cut d := by
  have g := atRay h
  rw [Toll.Port.ray,Toll.Port.point,Toll.Port.site,atDate] at g
  unfold cut
  omega

theorem localTap : (plan h).q.tap (plan h).k=(basis d).tap (address d+1) :=
  Focus.location _ _ _

theorem atStart : (plan h).drift=(basis d).tap (address d+1)-ray d := by
  rw [Toll.Port.drift,localTap,atRay]

end Rule30.ForwardLoom.Median
