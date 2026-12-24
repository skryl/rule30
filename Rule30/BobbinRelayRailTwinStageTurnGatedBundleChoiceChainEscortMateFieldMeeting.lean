import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldGuard

/-! The unique meeting following a live launch preserves the absolute region
of validity for both probes. The origin of the comparison field never resets. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {M : Machine} {i j k : Nat} {x : Row} {p : Point}

theorem cycle (g : Supported M) (l : ¬M.done j) :
    ∃r b, meeting M j=beat 3 r b ∧ b+load M.d*M.next j=14*r+load M.d*j := by
  have t := pulseBudget (g.2.2 j l).1 false M.d (Dwell.delay M j) (count M j)
  unfold covered at t
  have u : load M.d*M.next j=gear M.d*(Dwell.delay M j+count M j) := by
    rw [(enough g l).2,←Nat.mul_assoc,←power]
  rw [meeting,point,hit,Flash.wall,pulse,part,Balanced.sum]
  exact ⟨_,_,rfl,by omega⟩

def Locale (x : Row) (M : Machine) (i : Nat) (p : Point) :=
  ∃r b j, p=Flow.Paths.join (beat 3 r b) Dwell.pin ∧
    b+load M.d*j=14*r+load M.d*i ∧ Port (Flow.Relay.move x (beat 3 r b)) M j

theorem reach (f : Port x M i) (g : Supported M) (v : Visit x M.d k p) :
    Locale x M i p := by
  induction v with
  | first =>
    refine ⟨0,0,i,rfl,by omega,?_⟩
    change Port (Flow.view _ 0 0) _ i
    rw [Flow.startView];exact f
  | @next n p q v t c ih =>
    obtain ⟨r,b,j,rfl,h,u⟩ := ih
    have l : ¬M.done j := by
      rw [←status u,Balanced.absolute,t]
      decide
    obtain ⟨r',b',e,a⟩ := cycle g l
    have d := (collision u g l q).mp c
    rw [e,Balanced.sum] at d
    refine ⟨_,_,M.next j,d,by omega,?_⟩
    have z := restored u g l
    rw [Flow.Relay.joined,e,Balanced.sum] at z
    exact z

theorem visitBit (f : Port x M i) (g : Supported M) (e : i%M.d=0)
    (v : Visit x M.d k p) : tap x p=read M (load M.d*i) p := by
  obtain ⟨r,b,j,rfl,h,_⟩ := reach f g v
  exact pinEq f e (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
