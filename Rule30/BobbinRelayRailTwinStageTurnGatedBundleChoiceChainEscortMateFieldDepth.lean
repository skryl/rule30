import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateFieldMeeting

/-! Every later pin lies deep inside the periodic region. This lower bound
grows with the initial argument and also holds for the terminal visit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
open Two.Residue (Machine)
open Balanced (beat)
open Flow.Paths (Point tap)
open Dwell (Supported)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {M : Machine} {x : Row} {i j k : Nat} {p : Point}

theorem depthStep (g : Supported M) (l : ¬M.done j) :
    ∃r b, meeting M j=beat 3 r b ∧ b+load M.d*M.next j=14*r+load M.d*j ∧ j≤r := by
  obtain ⟨r,b,e,a⟩ := cycle g l
  have t := congrArg Prod.snd e
  have v := (coordinates (g.2.2 j l).1 false M.d j (Dwell.delay M j) (count M j)).1
  rw [meeting,Spine.formula] at t
  dsimp only at t
  have z := location g l
  have d := Flash.grows g.1 l
  have y := Nat.mul_le_mul_left (load M.d) (show j≤M.next j by omega)
  have m := size M.pos
  have w := Nat.le_mul_of_pos_left j m.2.2.2.1
  rw [m.2.2.2.2,Nat.add_mul] at y
  rw [m.2.2.2.2] at z
  exact ⟨r,b,e,a,by omega⟩

theorem late (f : Port x M i) (g : Supported M) (v : Visit x M.d k p) :
    ∃r b j, p=Flow.Paths.join (beat 3 r b) Dwell.pin ∧
      b+load M.d*j=14*r+load M.d*i ∧ Port (Flow.Relay.move x (beat 3 r b)) M j ∧
      i≤j ∧ (0<k → i≤r) := by
  induction v with
  | first =>
    refine ⟨0,0,i,rfl,by omega,?_,Nat.le_refl _,by omega⟩
    change Port (Flow.view _ 0 0) _ i
    rw [Flow.startView];exact f
  | @next n p q v t c ih =>
    obtain ⟨r,b,j,rfl,h,u,y,_⟩ := ih
    have l : ¬M.done j := by
      rw [←status u,Balanced.absolute,t]
      decide
    obtain ⟨r',b',e,a,d⟩ := depthStep g l
    have w := (collision u g l q).mp c
    rw [e,Balanced.sum] at w
    refine ⟨_,_,M.next j,w,by omega,?_,Nat.le_trans y (Nat.le_of_lt (Flash.grows g.1 l)),by omega⟩
    have z := restored u g l
    rw [Flow.Relay.joined,e,Balanced.sum] at z
    exact z

theorem room (p : 0<M.d) : 24686≤load M.d := by
  have a := Nat.le_mul_of_pos_right (50000*M.d) (show 0<M.d+1 by omega)
  have b := (size p).2.2.2.2
  unfold pitch tile unit at b
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Escort.Mate.Field
