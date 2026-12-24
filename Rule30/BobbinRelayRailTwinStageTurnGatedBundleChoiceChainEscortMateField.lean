import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFixed

/-! A comparison field for the entire Mate instrument. One periodic track
travels east at speed one. One straight boundary travels west. The tracks
do not change each other. Their local readout is a single bit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

/-- The second component of a point is the ray, equal to 408 + time − site. -/
inductive Paint
  | plain (ink : Bool)
  | shaded (ink : Bool)
  deriving DecidableEq

def texture (M : Machine) (ray : Nat) : Paint :=
  let r := ray / 543348
  let k := ray % 543348
  if k=45410 then .plain (1==tape M r)
  else if k=46413 then .shaded (tape M r==0)
  else if k=46414 then .shaded (tape M r==1)
  else .plain false

def lit (y : Paint) (before : Bool) : Bool :=
  match y with
  | .plain ink => ink
  | .shaded ink => before || ink

def before (a : Nat) (p : Point) : Bool :=
  decide (543348*p.1 + 370290*46414 < 370290*p.2 + 543348*(15*a+31665))

def read (M : Machine) (a : Nat) (p : Point) := lit (texture M p.2) (before a p)

theorem stripe (M : Machine) (ray : Nat) :
    texture M (ray + 543348*period M.d) = texture M ray := by
  simp only [texture,Nat.add_mul_div_left _ _ (by decide : 0<543348),
    Nat.add_mul_mod_self_left,periodic]

/-- Position of the first cell outside the lit half-line. -/
def edge (a t : Nat) : Int :=
  408 + ((543348*(15*(a : Int)+31665) - 370290*46414 - 173058*t + 370289)/370290)

theorem boundary (a : Nat) (p : Point) :
    before a p=true ↔ 408 + (p.1 : Int) - p.2 < edge a p.1 := by
  simp only [before,decide_eq_true_eq,edge]
  omega

theorem speed (a t : Nat) :
    edge a (t+1)=edge a t ∨ edge a (t+1)=edge a t-1 := by
  unfold edge
  omega

theorem east (M : Machine) (a : Nat) (p : Point) :
    texture M (Flow.Paths.join p (a,0)).2 = texture M p.2 := rfl

theorem phase (M : Machine) {i : Nat} (e : i%M.d=0) (r : Nat) :
    tape M (pitch M.d*i+r)=tape M r := by
  have v := Nat.mod_add_div i M.d
  rw [e,Nat.zero_add] at v
  have a : pitch M.d*i=period M.d*(i/M.d) := by rw [period,Nat.mul_assoc,v]
  rw [a,Nat.add_comm]
  exact congrFun (cycleTape M (i/M.d)) r

theorem lampValue (M : Machine) (a r b : Nat) :
    read M a (Flow.Paths.join (beat 3 r b) Dwell.pin) = (1==tape M r) := by
  rw [read,Spine.formula]
  dsimp only [Flow.Paths.join,texture,Dwell.pin]
  rw [show (181116*3*r+45410)/543348=r by omega,
    show (181116*3*r+45410)%543348=45410 by omega,if_pos rfl]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
