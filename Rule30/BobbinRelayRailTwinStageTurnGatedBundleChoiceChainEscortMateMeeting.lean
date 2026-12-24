import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateIndex

/-!
The independent pulse trains meet once and only once, encoding the new argument.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {M : Machine} {d h k r j m : Nat}

theorem together (a : 0<d) (e : Dwell.lane h) :
    point d false j h m k=point d true j h m r ↔
    r=k ∧ h*(m+k)=unit d*(42*j+m) := by
  obtain ⟨x,y⟩ := coordinates e false d j m k
  obtain ⟨u,v⟩ := coordinates e true d j m r
  rw [←compare a e]
  constructor
  · intro t
    rw [t] at x y
    have w : gear d*(m+r)=gear d*(m+k) := by omega
    have g : 0<gear d := by unfold gear;omega
    have t₁ := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left g w)
    subst r
    exact ⟨rfl,by omega⟩
  rintro ⟨rfl,b⟩
  apply Prod.ext <;> omega

def count (M : Machine) (j : Nat) := unit M.d*M.next j-Dwell.delay M j

theorem enough (s : Supported M) (l : ¬M.done j) :
    0<count M j ∧ Dwell.delay M j+count M j=unit M.d*M.next j := by
  have y := (Dwell.waitBounds s l).2.1
  have t := (size M.pos).1
  have f := Flash.grows s.1 l
  have z := Nat.le_mul_of_pos_right (unit M.d) (show 0<M.next j by omega)
  unfold count;omega

theorem unique (s : Supported M) (l : ¬M.done j) :
    point M.d false j (Dwell.key M j) (Dwell.delay M j) k=point M.d true j (Dwell.key M j) (Dwell.delay M j) r ↔
      r=k ∧ k=count M j := by
  have u := (s.2.2 j l).1
  have z := Dwell.bounds u
  rw [together M.pos u,←Dwell.law s l,Nat.mul_left_comm (unit M.d) (Dwell.key M j),
    ←(enough s l).2]
  exact and_congr_right (fun _ =>
    ⟨fun b => Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0<Dwell.key M j) b),
     by rintro rfl;rfl⟩)

theorem location (s : Supported M) (l : ¬M.done j) :
    pitch M.d*j+atIndex M.d false j (Dwell.key M j) (Dwell.delay M j) (count M j)=load M.d*M.next j := by
  have u := (s.2.2 j l).1
  have t : weight M.d false*(42*j)=pitch M.d*j := by
    simp only [weight,width,Bool.false_eq_true,ite_false,Nat.mul_one,pitch]
    ac_rfl
  rw [atIndex,indexAt,(enough s l).2,shift,if_neg (by decide),Nat.zero_mul,Nat.zero_add,
    ←Nat.add_assoc,←t,←Nat.mul_add,←Dwell.law s l,Nat.add_comm,
    ←Nat.mul_assoc,←Nat.mul_assoc,←Nat.add_mul,law false u]

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
