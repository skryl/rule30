import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldCopy
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldDepth
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasCone

/-! An arbitrary bounded time interval around the pin, including its past.
These are raw Rule 30 observations of an entire half-line. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

abbrev Window (k : Nat) := Fin (2*k+1) → Nat → Bool

/-- Times from k ticks before to k ticks after p, through k cells east of p. -/
def window (x : Row) (k : Nat) (p : Point) : Window k :=
  fun h z => Rule30.run x (p.1-k+h.val) (site p+k-z)

def pinAt (r b : Nat) := Flow.Paths.join (beat 3 r b) Dwell.pin

def earlier (r b k : Nat) := beat 3 (r-k) (b+24671*k)

def elapsed (k m : Nat) := 15*k-k+m
def position (k z : Nat) : Int := 408+(k:Int)-z-45410-543333*k

variable {M : Machine} {x y : Row} {i j r b n k : Nat} {p : Point}

theorem viewWindow (x : Row) (u : Point) (b : Nat) (h : k≤r)
    (m : Fin (2*k+1)) (z : Nat) :
    window x k (Flow.Paths.join (pinAt r b) u) m z=
      Rule30.run (Flow.Relay.move x (Flow.Paths.join (earlier r b k) u))
        (elapsed k m.val) (position k z) := by
  rw [window,Flow.Relay.move,Flow.resumed]
  simp only [pinAt,earlier,Spine.formula,Dwell.pin,site,elapsed,position,Flow.Paths.join]
  congr 1 <;> omega

theorem buried (b : Nat) (h : k≤r) : k≤(pinAt r b).1 := by
  simp only [pinAt,Spine.formula,Dwell.pin,Flow.Paths.join]
  omega

theorem windowCopy (f : Port x M i) (g : Port y M j) (e : i%M.d=0) (u : j%M.d=0)
    (w : enoughStock M.d i n) (h : k≤r) (a : b+24685*k≤14*r+load M.d*i) :
    window x k (pinAt r b)=window y k (Flow.Paths.join (pinAt r b) (shiftBy M.d n)) := by
  have covered : b+24671*k≤14*(r-k)+load M.d*i := by omega
  have common (z : Int) (t : z≤407) :
      Flow.Relay.move x (earlier r b k) z=
        Flow.Relay.move y (Flow.Paths.join (earlier r b k) (shiftBy M.d n)) z := by
    have c := stockCopy f g e u w covered (407-z).toNat
    rw [show (407 : Int)-↑(407-z).toNat=z by omega] at c
    exact c
  funext m z
  rw [viewWindow y _ b h]
  have c := viewWindow x (0,0) b h m z
  change window x k (pinAt r b) m z=
    Rule30.run (Flow.Relay.move x (earlier r b k)) (elapsed k m.val) (position k z) at c
  rw [c]
  apply Spine.Atlas.cone _ _ _ common
  have := m.isLt
  unfold elapsed position
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
