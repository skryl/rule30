import Rule30.CouplerStripeDockCarrier

/-! Every finite set of occupied slots gives an exact common
return of the local trajectories after the six-periodic carrier
clears. The western half-line may keep changing. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Echo (x y : Row) := ∀t≥4,Tail (ray y t) (ray x t) (-15)
def cycle (m w : Nat) := 2^(edge m w+15)

theorem echo {p : Code} {w : Nat} (h : bounded p w) (m a : Nat) :
    Echo (field p m) (ray (field p m) (cycle m w*a)) := by
  have b : Tail (ray (field p m) 4) Stripe.blank (-15+↑(edge m w+15:Nat)) := by
    rw [show (-15:Int)+↑(edge m w+15:Nat)=↑(edge m w) by omega]
    exact vanish h _
  have g := Stripe.finiteRay b a
  rw [←Stripe.rayAdd] at g
  intro t l
  rw [←Stripe.rayAdd,show cycle m w*a+t=4+2^(edge m w+15)*a+(t-4) by
    unfold cycle;omega,Stripe.rayAdd]
  have e := Stripe.rayTail g (t-4)
  rw [←Stripe.rayAdd _ 4 (t-4),show 4+(t-4)=t by omega] at e
  exact e

variable {x y : Row} {m N q : Nat} {r s : Bits} {b : Bool}

theorem Echo.frame (g : Echo x y) (u : Nat) : Tail (current y u) (current x u) (-1) := by
  intro i l
  have h := g (14+u) (by omega) (i-14) (by omega)
  rw [ray,offset,ray,offset,show i-14+↑(14+u:Nat)=i+↑u by omega,run_add,run_add] at h
  exact h

theorem Echo.flag (g : Echo x y) (m t : Nat) (l : 6≤t) :
    Dock.flag y m t=Dock.flag x m t := g t (by omega) _ (by rw [originAt];omega)

theorem Countdown.same (h : Countdown x m b) (e : Tail y x (-1)) :
    Countdown y m b := by
  refine ⟨(e _ (by omega)).trans h.actual,?_,?_⟩
  · intro j l
    dsimp only
    rw [localRun e _ _ (by unfold clock;omega),
      localRun e _ (↑(pin m)-↑(clock j)) (by rw [Splice.position];unfold steps at l;unfold clock;omega)]
    exact h.tests _ l
  intro j l d u
  rw [aligned,localRun e _ _ (by unfold clock;omega),localRun e _ _ (by unfold clock;omega)]
  exact h.motion _ l _ u

theorem Turns.again (h : Turns x m N q r s) (e : Echo x y) :
    Turns y m N q r s :=
  ⟨fun j l => (h.count j l).same (e.frame _),
    fun j l => physical ((h.count j l).same (e.frame _))⟩

end Rule30.WriteChain.Dock
