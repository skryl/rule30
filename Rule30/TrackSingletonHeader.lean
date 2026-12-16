import Rule30.TrackSingletonRoute

/-! For the actual eight-rule table the single unmounted sender
is a finite row on zero tails with an unchanging literal header. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false

open Queue.Flare.Focus (rawOrigin train)
variable (q : Clock) (P w : Word)

def equipped (c : Clock) := c.E=epoch q w ∧ c.Loaded (Shape.table P)
def raw := Queue.Fast.raw (Shape.table P)
def base := Landing.base (Shape.table P)

theorem ready (h : q.Loaded (Shape.table P)) :
    equipped q P w (sender q w) := by
  have g (r : Nat) : (Queue.Flare.Focus.age q r).E=r := rfl
  exact ⟨g _,Queue.Flare.Focus.agedLoaded q _ h⟩

theorem literal : equipped (base P) P w (sender (base P) w) :=
  ready _ P w (Queue.Flare.Focus.literal _)

theorem power : (base P).P=2^Queue.Flare.Focus.orderOf (raw P) :=
  Queue.Flare.Focus.power _

theorem rawLeft (u : Word) (r : Nat) :
    ∀i< -↑(2*(1+(rawOrigin u).P*r):Nat),(rawOrigin u).row r i=false := by
  rw [Clock.row,show (rawOrigin u).x=Ruler.frame (Queue.Flare.Focus.train u).seed 1 by rfl,
    ←Ruler.add]
  intro i l
  rw [Ruler.frame]
  apply ((Queue.Flare.Focus.train u).start.after _).2
  change _<0-_
  omega

theorem rawRight (u : Word) (r : Nat) :
    ∀i≥(↑u.length:Int)+2,(rawOrigin u).row r i=false :=
  Queue.Flare.Focus.blank _ _ (Queue.Flare.Focus.room u) _

theorem outside :
    let q := base P
    let x := (sender q w).x
    (∀i< -↑(2*(1+q.P*epoch q w):Nat),x i=false) ∧
    ∀i≥(↑(raw P).length:Int)+2,x i=false :=
  ⟨rawLeft (raw P) _,rawRight (raw P) _⟩

end Rule30.TrackSingleton
