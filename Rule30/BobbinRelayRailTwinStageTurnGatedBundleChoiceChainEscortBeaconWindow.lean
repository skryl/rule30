import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconQuiet

/-!
Read a coarse external enable and a physical pin. The pin marks the exact return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {d t : Nat} {x : Row} {p q : Point}

/-- Time is elapsed ticks. Rays increase into the western stock.
Inside this strip the external enable bit may vary arbitrarily. -/
def Allows (d : Nat) (E : Point → Bool) :=
  (∀ r,E (beat 3 r (13*r))=true) ∧
  (∀ r z,13*r+900*d<z → E (beat 3 r z)=false)

def buckets (t : Nat) (p : Point) :=
  decide (p.1/t≤(370275*(p.2/543348))/t)

theorem stamp (r z : Nat) : beat 3 r z=(370080*r+15*z,543348*r) := by
  rw [Spine.formula]

theorem coarse (a : 0<t) (b : t≤13500*d) : Allows d (buckets t) := by
  constructor
  · intro r
    rw [buckets,stamp]
    dsimp only
    rw [Nat.mul_div_cancel_left _ (by decide),show 370080*r+15*(13*r)=370275*r by omega]
    simp
  intro r z e
  rw [buckets,stamp]
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide),decide_eq_false_iff_not]
  have u : (370275*r+t)/t≤(370080*r+15*z)/t := by
    rw [Nat.le_div_iff_mul_le a]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
  rw [Nat.add_div_right _ a] at u
  omega

def high (x : Row) (p : Point) := tap x (Flow.Paths.join p Dwell.pin)
def fire (x : Row) (E : Point → Bool) (p : Point) := E p && high x p

inductive Seek (x : Row) (E : Point → Bool) : Point → Point → Prop
  | found {p} : fire x E p=true → Seek x E p p
  | more {p q} : fire x E p=false → Seek x E (Flow.Paths.join p Dwell.retreat) q →
      Seek x E p q

def returnTo (x : Row) (E : Point → Bool) (p q : Point) :=
  Seek x E (Flow.Paths.join p Dwell.leave) q

theorem walk (E : Point → Bool) (f : Nat→Point) (k : Nat)
    (e : ∀j,f (j+1)=Flow.Paths.join (f j) Dwell.retreat)
    (b : ∀j<k,fire x E (f j)=false) (z : fire x E (f k)=true) :
    Seek x E (f 0) q ↔ q=f k := by
  induction k generalizing f with
  | zero =>
    constructor
    · intro h
      cases h with
      | found _ => rfl
      | more u _ => rw [z] at u;contradiction
    rintro rfl;exact .found z
  | succ k ih =>
    have t := b 0 (by omega)
    have y := ih (fun j => f (j+1)) (fun j => e (j+1)) (fun j a => b _ (by omega)) z
    dsimp only at y
    rw [e 0] at y
    constructor
    · intro h
      cases h with
      | found u => rw [t] at u;contradiction
      | more _ u => exact y.mp u
    exact fun u => .more t (y.mpr u)

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
